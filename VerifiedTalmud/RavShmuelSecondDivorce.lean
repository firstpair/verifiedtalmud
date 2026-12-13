import VerifiedTalmud.Catalog
/-! 109b:14. Restrict to Rav and Shmuel and the reported case of the second marriage. This does not decide the opening objection about Rav. Take the requirement of a divorce from the second husband as the only observable. -/
namespace Talmud.RavShmuelSecondDivorce
open Catalog

def words : List String := ["וסבר", "רב", "אי", "בעל", "אין", "אי", "לא", "בעל", "לא", "והא", "איתמר", "קטנה", "שלא", "מיאנה", "והגדילה", "ועמדה", "ונשאת", "רב", "אמר", "אינה", "צריכה", "גט", "משני", "ושמואל", "אמר", "צריכה", "גט", "משני"]

def needsSecond (p : Person) := p = «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 1 = ["ושמואל"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 6 = ["קטנה", "שלא", "מיאנה", "והגדילה", "ועמדה", "ונשאת"] ∧
     (words.drop 17).take 6 = ["רב", "אמר", "אינה", "צריכה", "גט", "משני"] ∧
     (words.drop 23).take 5 = ["ושמואל", "אמר", "צריכה", "גט", "משני"]) ∧
    ((p = «rav» ∨ p = «shmuel-(amora)») → (¬ needsSecond p ↔ p = «rav»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl | rfl) <;> simp [needsSecond] <;> decide

theorem consequence (p q : Person) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 4 = ["אינה", "צריכה", "גט", "משני"] ∧
     (words.drop 23).take 5 = ["ושמואל", "אמר", "צריכה", "גט", "משני"]) ∧
    ((p = «rav» ∨ p = «shmuel-(amora)») → (q = «rav» ∨ q = «shmuel-(amora)») → ((needsSecond p ↔ needsSecond q) ↔ p = q)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl | rfl) (rfl | rfl) <;> simp [needsSecond] <;> decide

end Talmud.RavShmuelSecondDivorce
