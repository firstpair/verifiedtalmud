import VerifiedTalmud.Catalog
/-! 12b:7–8. The first flag marks an animal of seventh-year produce, the second the firstborn obligation as against the priestly gifts. “For eating” is said of seventh-year produce, not for burning, and a firstborn may end up burned, so it is exempt. The gifts are eaten, so “for eating” applies to them. The firstborn law of an ordinary animal is unaffected. -/
namespace Talmud.SeventhYearAnimalAndTheFirstborn
open Catalog

def paragraph7 : List String := ["ואמר", "רב", "חסדא", "בהמת", "שביעית", "פטורה", "מן", "הבכורה", "וחייבת", "במתנות"]
def paragraph8 : List String := ["פטורה", "מן", "הבכורה", "לאכלה", "אמר", "רחמנא", "ולא", "לשריפה", "וחייבת", "במתנות", "דלאכלה", "קרינא", "בה"]

def words : List String := paragraph7 ++ paragraph8
abbrev owes (seventhYear firstbornLaw : Bool) := !(seventhYear && firstbornLaw)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "חסדא"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["בהמת", "שביעית", "פטורה", "מן", "הבכורה"]) ∧
    (owes s f = false ↔ (s = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 18).take 5 = ["וחייבת", "במתנות", "דלאכלה", "קרינא", "בה"]) ∧
    (owes s false = true ∧ owes false f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.SeventhYearAnimalAndTheFirstborn
