import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51a:12. Each flag codes the ruling implied by one of his statements. Count Rabba bar bar Ḥana, Rabbi Yoḥanan ben Elazar who told him, and the sage he followed into the garden. That sage is abbreviated in the text and is not linked. -/
namespace Talmud.GardenReportConflict
open Catalog

def words : List String := ["ופליגא", "דידיה", "אדידיה", "דאמר", "רבה", "בר", "בר", "חנה", "סח", "לי", "רבי", "יוחנן", "בן", "אלעזר", "פעם", "אחת", "נכנסתי", "אחר", "ר\"ש", "בן", "רבי", "יוסי", "בן", "לקוניא", "לגינה"]

abbrev conflict (first second : Bool) := first != second

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yohanan-b-elazar» then decide ((words.drop 11).take 3 = ["יוחנן", "בן", "אלעזר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yohanan-b-elazar» = true ∧
     (words.drop 0).take 3 = ["ופליגא", "דידיה", "אדידיה"]) ∧
    (conflict a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yohanan-b-elazar» = true ∧
     (words.drop 14).take 4 = ["פעם", "אחת", "נכנסתי", "אחר"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GardenReportConflict
