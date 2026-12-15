import VerifiedTalmud.Catalog
/-! 17a:18–19. For Rava the dilemma was whether Sabbaths count as separate bodies, so the plural answer of several girls fits plainly; the function is true only for the Sage on whose reading the plural fits as it stands. For Rav Ḥisda, “minor girls” means minor girls in general, not several girls with one man. The flags mark separate bodies and separate Sabbaths; either yields separate offerings. -/
namespace Talmud.MinorGirlsInThePlural
open Catalog

def paragraph18 : List String := ["ת\"ש", "הבא", "על", "הקטנות", "יוכיח", "בשלמא", "לרבא", "היינו", "דקתני", "קטנות"]
def paragraph19 : List String := ["אלא", "לרב", "חסדא", "מאי", "קטנות", "קטנות", "דעלמא"]

def words : List String := paragraph18 ++ paragraph19
abbrev pluralFitsPlainly (p : Person) : Bool := decide (p = «rava»)
abbrev separateOfferings (separateBodies separateSabbaths : Bool) : Bool := separateBodies || separateSabbaths

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["לרבא"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 5 = ["בשלמא", "לרבא", "היינו", "דקתני", "קטנות"]) ∧
    (∀ p : Person, pluralFitsPlainly p = true → p = «rava») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 15).take 2 = ["קטנות", "דעלמא"]) ∧
    (separateOfferings true s = true ∧ separateOfferings false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MinorGirlsInThePlural
