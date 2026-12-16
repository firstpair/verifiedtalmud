import VerifiedTalmud.Catalog
/-! 6:4:3. For the mixed claim in this gloss, true selects real estate and false selects vessels. Liability concerns the oath. Compare the admission wording in the opening mishna with the denial wording here. This is a comparison of the paired clauses, without assuming that one legally entails the other. -/
namespace Talmud.DenialAndAdmissionInTheMixedClaim
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָה.", "כָּפַר", "בְּמִקְצָת", "קַרְקָעוֹת", "חַיָיב.", "בְּמִקְצָת", "כֵּלִים", "פָּטוּר."]

abbrev denial1207 (land : Bool) := land
abbrev admission1207 (land : Bool) := !land

theorem textualCase (x : Bool) :
    ((words.drop 0).take 9 = ["כֵּינִי", "מַתְנִיתָה.", "כָּפַר", "בְּמִקְצָת", "קַרְקָעוֹת", "חַיָיב.", "בְּמִקְצָת", "כֵּלִים", "פָּטוּר."]) ∧
    (denial1207 x = true ↔ denial1207 (!x) = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    ((words.drop 2).take 7 = ["כָּפַר", "בְּמִקְצָת", "קַרְקָעוֹת", "חַיָיב.", "בְּמִקְצָת", "כֵּלִים", "פָּטוּר."]) ∧
    (denial1207 x ≠ admission1207 x ∧ denial1207 x = admission1207 (!x)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DenialAndAdmissionInTheMixedClaim
