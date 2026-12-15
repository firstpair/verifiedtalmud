import VerifiedTalmud.Catalog
/-! 12b:1–2. The first flag says the children belong to the hired worker, the second that the poor agree; the poor want it so, so that their own children may glean after them. The first flag says the child is an adult, the second that he is supported at his father’s table; support, not age, gives the find to the father. -/
namespace Talmud.AdultSupportedByHisFather
open Catalog

def paragraph1 : List String := ["עשו", "שאינו", "זוכה", "כזוכה", "מ\"ט", "עניים", "גופייהו", "ניחא", "להו", "כי", "היכי", "דכי", "אגרו", "לדידהו", "נלקוט", "בנייהו", "בתרייהו"]
def paragraph2 : List String := ["ופליגא", "דר'", "חייא", "בר", "אבא", "דאמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "לא", "גדול", "גדול", "ממש", "ולא", "קטן", "קטן", "ממש", "אלא", "גדול", "וסמוך", "על", "שלחן", "אביו", "זהו", "קטן", "קטן", "ואינו", "סמוך", "על", "שלחן", "אביו", "זהו", "גדול:"]

def words : List String := paragraph1 ++ paragraph2
abbrev gleaningCounts (childOfHired poorAgree : Bool) : Bool := childOfHired && poorAgree
abbrev findGoesToFather (adult supported : Bool) : Bool := (adult && supported) || (!adult && supported)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 23).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["עניים", "גופייהו", "ניחא", "להו"]) ∧
    (gleaningCounts a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 8 = ["לא", "גדול", "גדול", "ממש", "ולא", "קטן", "קטן", "ממש"]) ∧
    (findGoesToFather a b = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AdultSupportedByHisFather
