import VerifiedTalmud.Catalog
/-! 72b:17. Use the aligned explanation. Oven consecration is the first coordinate. Proper slaughter and sprinkling together fix the second. FirstOnly means proper slaughter followed by improper sprinkling. Leave its designation unresolved. -/
namespace Talmud.FixedDesignationOfTheTwoLoaves
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "הוקבעו", "ולא", "הוקבעו", "קא", "אמר"]

inductive Service where | bothProper | neitherProper | firstOnly deriving DecidableEq
abbrev status (disputed : Bool) (s : Service) := (true, match s with | .bothProper => true | .neitherProper => false | .firstOnly => disputed)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 3 = ["הוקבעו", "ולא", "הוקבעו"]) ∧
    ((status d .bothProper).1 = true ∧ (status d .neitherProper).1 = true ∧ (status d .bothProper).2 ≠ (status d .neitherProper).2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Service) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 5 = ["הוקבעו", "ולא", "הוקבעו", "קא", "אמר"]) ∧
    (status true s ≠ status false s ↔ s = .firstOnly) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FixedDesignationOfTheTwoLoaves
