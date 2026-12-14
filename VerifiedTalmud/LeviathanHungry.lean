import VerifiedTalmud.Catalog
/-! 75a:1–2. The flag marks divine help. The second flag marks that it puts its head into the Garden of Eden. -/
namespace Talmud.LeviathanHungry
open Catalog

def paragraph1 : List String := ["קניגיא", "עם", "לויתן", "שנאמר", "(איוב", "מ,", "כה)", "התמשוך", "לויתן", "בחכה", "ובחבל", "תשקיע", "לשונו", "ואלמלא", "הקב\"ה", "עוזרו", "אין", "יכול", "לו", "שנאמר", "(איוב", "מ,", "יט)", "העושו", "יגש", "חרבו"]
def paragraph2 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן", "בשעה", "שלויתן", "רעב", "מוציא", "הבל", "מפיו", "ומרתיח", "כל", "מימות", "שבמצולה", "שנאמר", "(איוב", "מא,", "כג)", "ירתיח", "כסיר", "מצולה", "ואלמלא", "מכניס", "ראשו", "לגן", "עדן", "אין", "כל", "בריה", "יכולה", "לעמוד", "בריחו", "שנאמר", "(איוב", "מא,", "כג)", "ים", "ישים", "כמרקחה"]

def words : List String := paragraph1 ++ paragraph2
abbrev prevails (divineHelp : Bool) := divineHelp
abbrev creaturesEndure (hungry headInEden : Bool) := !hungry || headInEden

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 28).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 4 = ["עוזרו", "אין", "יכול", "לו"]) ∧
    (prevails h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 50).take 11 = ["ואלמלא", "מכניס", "ראשו", "לגן", "עדן", "אין", "כל", "בריה", "יכולה", "לעמוד", "בריחו"]) ∧
    (creaturesEndure true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LeviathanHungry
