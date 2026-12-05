import json

path = r'C:\Users\mattj\AppData\Roaming\Code\User\workspaceStorage\ea037154bbdbcae69d0b349c5483b63a\GitHub.copilot-chat\transcripts\a59c0d46-454e-4742-809a-7c5e75e34693.jsonl'

print('Searching for trim_end in visualizer_engine entries...')
count = 0
with open(path, 'r', encoding='utf-8', errors='ignore') as f:
    for i, line in enumerate(f):
        if 'trim_end' in line and 'visualizer_engine' in line and count < 3:
            try:
                obj = json.loads(line)
                t = obj.get('type', '')
                print(f'Line {i}: type={t}')
                data = obj.get('data', {})
                # Look for tool arguments
                for key in ['arguments', 'params', 'input']:
                    val = data.get(key)
                    if val and 'trim_end' in str(val):
                        s = str(val)
                        # Find context around trim_end
                        idx = s.find('trim_end')
                        print(f'  Key={key}: ...{s[max(0,idx-100):idx+200]}...')
                count += 1
            except Exception as e:
                print(f'Error: {e}')
