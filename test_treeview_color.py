"""Test ttk Treeview tag foreground color."""
import tkinter as tk
from tkinter import ttk

root = tk.Tk()
root.title("Treeview Color Test")

style = ttk.Style()
style.theme_use('clam')

tree = ttk.Treeview(root, columns=("name",), show="tree headings")
tree.heading("#0", text="#")
tree.heading("name", text="Name")

# Configure tags
tree.tag_configure('red_tag', foreground='#e74c3c', background='#d0dce5', font=("Segoe UI", 10, "bold"))
tree.tag_configure('blue_tag', foreground='#3498db', background='#d0dce5', font=("Segoe UI", 10, "bold"))
tree.tag_configure('green_tag', foreground='#2ecc71', background='#d0dce5', font=("Segoe UI", 10, "bold"))
tree.tag_configure('black_tag', foreground='#000000', background='#d0dce5', font=("Segoe UI", 10, "bold"))

# Insert items
tree.insert('', 'end', text='1', values=("Red Item",), tags=('red_tag',))
tree.insert('', 'end', text='2', values=("Blue Item",), tags=('blue_tag',))
tree.insert('', 'end', text='3', values=("Green Item",), tags=('green_tag',))
tree.insert('', 'end', text='4', values=("Black Item",), tags=('black_tag',))

tree.pack(fill="both", expand=True, padx=10, pady=10)

print("Tags configured:")
for tag in ['red_tag', 'blue_tag', 'green_tag', 'black_tag']:
    print(f"  {tag}: {tree.tag_configure(tag)}")

root.mainloop()
