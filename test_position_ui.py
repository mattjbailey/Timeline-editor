#!/usr/bin/env python3
"""Test script to verify position preset UI behavior."""

import sys
from PyQt6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
    QPushButton, QSlider, QSpinBox, QLabel
)
from PyQt6.QtCore import Qt


class NoWheelSlider(QSlider):
    """Slider that ignores wheel events."""
    def wheelEvent(self, event):
        event.ignore()


class TestWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Position UI Test")
        self.setMinimumSize(600, 400)
        
        central = QWidget()
        self.setCentralWidget(central)
        layout = QVBoxLayout(central)
        
        # Button selection test
        layout.addWidget(QLabel("=== BUTTON SELECTION TEST ==="))
        btn_layout = QHBoxLayout()
        self.buttons = {}
        self.selected_btn_id = None
        
        unselected_style = """
            QPushButton {
                font-size: 16px;
                font-weight: bold;
                padding: 12px 18px;
                border: 2px solid #444;
                border-radius: 10px;
                background-color: #2d2d2d;
                color: #ccc;
            }
            QPushButton:hover {
                background-color: #3d3d3d;
                border-color: #c97a50;
            }
        """
        selected_style = """
            QPushButton {
                font-size: 16px;
                font-weight: bold;
                padding: 12px 18px;
                border: 2px solid #c97a50;
                border-radius: 10px;
                background-color: #c97a50;
                color: white;
            }
            QPushButton:hover {
                background-color: #d98a60;
            }
        """
        
        for i in range(3):
            btn = QPushButton(f"📍 Preset {i+1}")
            btn.setMinimumHeight(60)
            btn.setStyleSheet(unselected_style)
            btn.setProperty("preset_id", f"preset_{i}")
            btn.setProperty("unselected_style", unselected_style)
            btn.setProperty("selected_style", selected_style)
            btn.clicked.connect(lambda checked, pid=f"preset_{i}": self.on_button_clicked(pid))
            btn_layout.addWidget(btn)
            self.buttons[f"preset_{i}"] = btn
        
        layout.addLayout(btn_layout)
        
        # Slider test
        layout.addWidget(QLabel("\n=== SLIDER UPDATE TEST ==="))
        
        slider_layout = QHBoxLayout()
        slider_layout.addWidget(QLabel("Pan:"))
        
        self.pan_slider = NoWheelSlider(Qt.Orientation.Horizontal)
        self.pan_slider.setRange(0, 255)
        self.pan_slider.setValue(128)
        self.pan_slider.setMinimumHeight(35)
        self.pan_slider.setStyleSheet("""
            QSlider::groove:horizontal {
                height: 20px;
                background: #3d3d3d;
                border-radius: 10px;
            }
            QSlider::handle:horizontal {
                background: #c97a50;
                width: 30px;
                height: 30px;
                margin: -5px 0;
                border-radius: 15px;
            }
        """)
        slider_layout.addWidget(self.pan_slider)
        
        self.pan_spinbox = QSpinBox()
        self.pan_spinbox.setRange(0, 255)
        self.pan_spinbox.setValue(128)
        slider_layout.addWidget(self.pan_spinbox)
        
        # Sync slider and spinbox
        self.pan_slider.valueChanged.connect(self.on_slider_changed)
        self.pan_spinbox.valueChanged.connect(self.on_spinbox_changed)
        
        layout.addLayout(slider_layout)
        
        # Test buttons
        test_btn_layout = QHBoxLayout()
        
        btn_set_50 = QPushButton("Set Slider to 50")
        btn_set_50.clicked.connect(lambda: self.update_slider(50))
        test_btn_layout.addWidget(btn_set_50)
        
        btn_set_200 = QPushButton("Set Slider to 200")
        btn_set_200.clicked.connect(lambda: self.update_slider(200))
        test_btn_layout.addWidget(btn_set_200)
        
        layout.addLayout(test_btn_layout)
        
        # Status label
        self.status_label = QLabel("Status: Ready")
        layout.addWidget(self.status_label)
        
        layout.addStretch()
        
        self.setStyleSheet("background-color: #1e1e1e; color: #ccc;")
    
    def on_button_clicked(self, preset_id: str):
        """Handle button click - only one selected at a time."""
        print(f"[TEST] Button clicked: {preset_id}")
        
        for pid, btn in self.buttons.items():
            if pid == preset_id:
                style = btn.property("selected_style")
                print(f"[TEST] Setting button '{btn.text()}' to SELECTED")
                btn.setStyleSheet(style)
            else:
                style = btn.property("unselected_style")
                btn.setStyleSheet(style)
        
        self.selected_btn_id = preset_id
        self.status_label.setText(f"Selected: {preset_id}")
        
        # Simulate loading preset - update slider
        if preset_id == "preset_0":
            self.update_slider(25)
        elif preset_id == "preset_1":
            self.update_slider(128)
        else:
            self.update_slider(230)
    
    def update_slider(self, value: int):
        """Update slider value - test different methods."""
        print(f"[TEST] Updating slider to {value}")
        
        # Block signals to prevent feedback loops
        self.pan_slider.blockSignals(True)
        self.pan_spinbox.blockSignals(True)
        
        # Method 1: setValue (may not update visually immediately)
        # self.pan_slider.setValue(value)
        
        # Method 2: setSliderPosition (should update visually immediately)
        self.pan_slider.setSliderPosition(value)
        self.pan_spinbox.setValue(value)
        
        self.pan_slider.blockSignals(False)
        self.pan_spinbox.blockSignals(False)
        
        # Force repaint
        self.pan_slider.update()
        self.pan_slider.repaint()
        
        print(f"[TEST] Slider value now: {self.pan_slider.value()}, position: {self.pan_slider.sliderPosition()}")
        self.status_label.setText(f"Slider set to {value}")
    
    def on_slider_changed(self, value: int):
        """Handle slider change."""
        print(f"[TEST] Slider changed to {value}")
        self.pan_spinbox.blockSignals(True)
        self.pan_spinbox.setValue(value)
        self.pan_spinbox.blockSignals(False)
    
    def on_spinbox_changed(self, value: int):
        """Handle spinbox change."""
        print(f"[TEST] Spinbox changed to {value}")
        self.pan_slider.blockSignals(True)
        self.pan_slider.setValue(value)
        self.pan_slider.blockSignals(False)


if __name__ == "__main__":
    app = QApplication(sys.argv)
    window = TestWindow()
    window.show()
    sys.exit(app.exec())
