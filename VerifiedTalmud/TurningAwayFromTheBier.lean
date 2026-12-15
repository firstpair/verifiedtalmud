import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:23. For mourning a sage measure time from the procession. Track only temporary tacking of the torn garment. Use the catalog entry with the stated patronymic for Yitzhak bar Ami. Assume the turning time is fixed. -/
namespace Talmud.TurningAwayFromTheBier
open Catalog

def words : List String := ["סבור", "דלא", "למישלל", "קרעייהו", "אמר", "להו", "ר'", "יצחק", "בר", "אמי", "חכם", "כיון", "שהחזירו", "פניהם", "מאחורי", "המטה", "שוללין"]

abbrev mayTack (turned now : Nat) := turned ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-ami» then decide ((words.drop 6).take 4 = ["ר'", "יצחק", "בר", "אמי"]) else
  false

theorem textualCase (t now : Nat) :
    (inPassage «rav-yitzhak-b-ami» = true ∧
     (words.drop 0).take 4 = ["סבור", "דלא", "למישלל", "קרעייהו"]) ∧
    (now < t → ¬ mayTack t now) := by
  refine ⟨by decide, ?_⟩
  unfold mayTack; omega

theorem consequence (t n : Nat) :
    (inPassage «rav-yitzhak-b-ami» = true ∧
     (words.drop 11).take 6 = ["כיון", "שהחזירו", "פניהם", "מאחורי", "המטה", "שוללין"]) ∧
    (mayTack t t ∧ mayTack t (t + n)) := by
  refine ⟨by decide, ?_⟩
  unfold mayTack; omega

end Talmud.TurningAwayFromTheBier
