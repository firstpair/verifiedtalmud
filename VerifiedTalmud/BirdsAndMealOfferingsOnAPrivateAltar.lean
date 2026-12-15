import VerifiedTalmud.Catalog
/-! 69a:6–7. Kind 0 is an animal offering, 1 a meal offering, 2 a bird; the flag marks the view that meal offerings were brought on a private altar. Rav Sheshet: on the view that they were not, birds were not either, since the verse says “offerings” and not meal offerings or birds. On either view, birds on a private altar stand or fall with meal offerings. -/
namespace Talmud.BirdsAndMealOfferingsOnAPrivateAltar
open Catalog

def paragraph6 : List String := ["וכי", "תימא", "אין", "מנחה", "בבמה", "אין", "עופות", "נמי", "בבמה"]
def paragraph7 : List String := ["דאמר", "רב", "ששת", "לדברי", "האומר", "יש", "מנחה", "בבמה", "יש", "עופות", "בבמה", "לדברי", "האומר", "אין", "מנחה", "אין", "עופות", "מ\"ט", "זבחים", "ולא", "מנחות", "זבחים", "ולא", "עופות"]

def words : List String := paragraph6 ++ paragraph7
abbrev offered (mealView : Bool) (kind : Nat) : Bool := if kind = 0 then true else mealView

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 9).take 3 = ["דאמר", "רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 6 = ["זבחים", "ולא", "מנחות", "זבחים", "ולא", "עופות"]) ∧
    (offered false 0 = true ∧ offered false 1 = false ∧ offered false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 4 = ["אין", "עופות", "נמי", "בבמה"]) ∧
    (offered true 2 = offered true 1 ∧ offered false 2 = offered false 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdsAndMealOfferingsOnAPrivateAltar
