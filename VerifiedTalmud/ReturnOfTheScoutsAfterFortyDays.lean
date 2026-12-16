import VerifiedTalmud.Catalog
/-! 34b:14. The aligned quotation completes Numbers 13:25 with forty days. Use elapsed days from a common origin, without assigning calendar dates. On 35a the interpretation of their going and coming supplies a further comparison. The same chronology can accompany either equal or differing intentions. -/
namespace Talmud.ReturnOfTheScoutsAfterFortyDays
open Catalog

def words : List String := ["(במדבר", "יג,", "כה)", "וישובו", "מתור", "הארץ"]

abbrev span901 (depart back : Nat) := back = depart + 40

theorem textualCase (d r : Nat) :
    ((words.drop 3).take 3 = ["וישובו", "מתור", "הארץ"]) ∧
    (span901 d r → d = r - 40 ∧ d < r) := by
  refine ⟨by decide, ?_⟩
  unfold span901
  omega

theorem consequence  :
    ((words.drop 3).take 3 = ["וישובו", "מתור", "הארץ"]) ∧
    (∃ d r : Nat, span901 d r ∧ ∃ settingOut returning : Bool, settingOut ≠ returning) := by
  refine ⟨by decide, ?_⟩
  exact ⟨0, 40, rfl, true, false, by decide⟩

end Talmud.ReturnOfTheScoutsAfterFortyDays
