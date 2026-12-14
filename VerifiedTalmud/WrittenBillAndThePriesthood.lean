import VerifiedTalmud.Catalog
/-! 81a:2–3. The first flag marks the stricter of the two houses, for which writing suffices. On the other view even a bill given on a condition does not disqualify unless the condition was met. The flags mark that he wrote a bill and that she still lives with him and attends him. Shmuel’s answer lies outside the cited span. -/
namespace Talmud.WrittenBillAndThePriesthood
open Catalog

def paragraph2 : List String := ["מתני׳", "כתב", "לגרש", "את", "אשתו", "ונמלך", "ב\"ש", "אומרים", "פסלה", "מן", "הכהונה", "וב\"ה", "אומרים", "אע\"פ", "שנתנו", "לה", "על", "תנאי", "ולא", "נעשה", "התנאי", "לא", "פסלה", "מן", "הכהונה:"]
def paragraph3 : List String := ["גמ׳", "שלח", "ליה", "רב", "יוסף", "בריה", "דרב", "מנשה", "מדויל", "לשמואל", "ילמדנו", "רבינו", "יצא", "עליו", "קול", "איש", "פלוני", "כהן", "כתב", "גט", "לאשתו", "ויושבת", "תחתיו", "ומשמשתו", "מהו"]

def words : List String := paragraph2 ++ paragraph3
abbrev disqualified (strictView written handedOver conditionMet : Bool) := if strictView then written else handedOver && conditionMet
abbrev rumorOfDivorce (wroteBill stillWithHim : Bool) := wroteBill && !stillWithHim

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-rav-menashya-of-dvil» then decide ((words.drop 28).take 6 = ["רב", "יוסף", "בריה", "דרב", "מנשה", "מדויל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 2 = ["לשמואל", "ילמדנו"]) else
  false

theorem textualCase (w g c : Bool) :
    (inPassage «rav-yosef-b-rav-menashya-of-dvil» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 5 = ["כתב", "לגרש", "את", "אשתו", "ונמלך"]) ∧
    (disqualified true true g c = true ∧ (disqualified false w true c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases g <;> cases c <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rav-yosef-b-rav-menashya-of-dvil» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 7 = ["כתב", "גט", "לאשתו", "ויושבת", "תחתיו", "ומשמשתו", "מהו"]) ∧
    (rumorOfDivorce w s = true ↔ (w = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.WrittenBillAndThePriesthood
