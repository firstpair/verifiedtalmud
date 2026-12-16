import VerifiedTalmud.Catalog
/-! 91b:9. None represents death abolished. A hundred represents the age in Isaiah’s example of death even in youth, without setting a universal lifespan. The answer assigns abolition of death to Israel and identifies the other group through the verse about strangers tending flocks. -/
namespace Talmud.UllasTwoHorizonsOfMortality
open Catalog

def words : List String := ["עולא", "רמי", "כתיב", "(ישעיהו", "כה,", "ח)", "בלע", "המות", "לנצח", "ומחה", "ה'", "דמעה", "מעל", "כל", "פנים", "וכתיב", "(ישעיהו", "סה,", "כ)", "כי", "הנער", "בן", "מאה", "שנה", "ימות", "לא", "יהיה", "משם", "עוד", "עול", "ימים", "לא", "קשיא", "כאן", "בישראל", "כאן", "בעובדי", "כוכבים", "ועובדי", "כוכבים", "מאי", "בעו", "התם", "הנך", "דכתיב", "בהו", "(ישעיהו", "סא,", "ה)", "ועמדו", "זרים", "ורעו", "צאנכם", "ובני", "נכר", "אכריכם", "וכורמיכם"]

abbrev mortality463 (israel : Bool) : Option Nat := if israel then none else some 100

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  if p = «isaiah» then decide ((words.drop 3).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 6).take 3 = ["בלע", "המות", "לנצח"] ∧
     (words.drop 19).take 6 = ["כי", "הנער", "בן", "מאה", "שנה", "ימות"]) ∧
    (¬ ∃ age : Option Nat, age = none ∧ age = some 100) := by
  refine ⟨by decide, ?_⟩
  intro ⟨_, h, k⟩; cases h; contradiction

theorem consequence (i : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 33).take 5 = ["כאן", "בישראל", "כאן", "בעובדי", "כוכבים"] ∧
     (words.drop 49).take 4 = ["ועמדו", "זרים", "ורעו", "צאנכם"]) ∧
    (mortality463 i = none ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.UllasTwoHorizonsOfMortality
