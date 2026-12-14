import VerifiedTalmud.Catalog
/-! 73a:12. One clean day for each day of bleeding; seven only after three days. No: “shall be for her” means she counts only her own day. -/
namespace Talmud.ZavaCountsOneForOne
open Catalog

def words : List String := ["ומנין", "שסופרת", "אחד", "לאחד", "ת\"ל", "יהיה", "לה", "יכול", "תספור", "שבעה", "לשנים", "ודין", "הוא", "ומה", "הוא", "שאין", "סופר", "אחד", "לאחד", "סופר", "שבעה", "לשנים", "היא", "שסופרת", "אחד", "לאחד", "אינו", "דין", "שתספור", "שבעה", "לשנים", "ת\"ל", "יהיה", "לה", "אינה", "סופרת", "אלא", "יומה"]

abbrev cleanDays (bleedingDays : Nat) (major : Bool) : Nat := if major then 7 else bleedingDays

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומנין", "שסופרת", "אחד", "לאחד"]) ∧
    (cleanDays 2 false = 2 ∧ cleanDays 3 true = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    ((words.drop 34).take 4 = ["אינה", "סופרת", "אלא", "יומה"]) ∧
    (d ≤ 2 → cleanDays d false < 7) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [cleanDays] <;> omega

end Talmud.ZavaCountsOneForOne
