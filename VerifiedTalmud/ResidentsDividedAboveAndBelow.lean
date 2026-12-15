import VerifiedTalmud.Catalog
/-! 79b:1–2. The first flag marks the Shabbat context, the second that people are strict about it. Rav Yehuda reports from Shmuel that residents are divided above as below; on Shabbat the roofs are separate domains. No: for a divorce what matters is whether people object, and they do not object that much; outside Shabbat and without strictness the roofs are not separate. -/
namespace Talmud.ResidentsDividedAboveAndBelow
open Catalog

def paragraph1 : List String := ["והא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "לא", "יעמוד", "אדם", "בגג", "זה", "ויקלוט", "מי", "גשמים", "מגגו", "של", "חבירו", "שכשם", "שדיורין", "חלוקין", "מלמטה", "כך", "דיורין", "חלוקין", "מלמעלה"]
def paragraph2 : List String := ["הני", "מילי", "לענין", "שבת", "אבל", "לענין", "גט", "משום", "קפידא", "הוא", "וכולי", "האי", "לא", "קפדי", "אינשי"]

def words : List String := paragraph1 ++ paragraph2
abbrev separate (shabbat strict : Bool) : Bool := shabbat || strict

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 8 = ["שכשם", "שדיורין", "חלוקין", "מלמטה", "כך", "דיורין", "חלוקין", "מלמעלה"]) ∧
    (separate s c = true ↔ s = true ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 10 = ["הני", "מילי", "לענין", "שבת", "אבל", "לענין", "גט", "משום", "קפידא", "הוא"]) ∧
    (separate false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidentsDividedAboveAndBelow
