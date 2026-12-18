import VerifiedTalmud.Catalog
/-! 23b:14. Times and cubits. Four times ten. -/
namespace Talmud.WalkTenTimesFour
open Catalog

def words : List String := ["ת\"ר", "הרוצה", "ליכנס", "לסעודת", "קבע", "מהלך", "עשרה", "פעמים", "ד'", "אמות", "או", "ד'", "פעמים", "י'", "אמות", "ויפנה", "ואח\"כ", "נכנס"]

abbrev distance2994 (times cubits : Nat) : Nat := times * cubits

theorem textualCase  :
    ((words.drop 5).take 5 = ["מהלך", "עשרה", "פעמים", "ד'", "אמות"]) ∧
    (distance2994 10 4 = 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["או", "ד'", "פעמים", "י'", "אמות"]) ∧
    (distance2994 4 10 = distance2994 10 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalkTenTimesFour
