import VerifiedTalmud.Catalog
/-! Model only the relative legal force of the two claims in the Mishnah. Exhaustion means the second has no greater force than the first. The answer to the first case starts on 111b. The repeated case gives equal standing to the two claims. A common degree, even zero, always exhausts the second claim in this model. The converse of that one-way test would need another comparison. -/
namespace Talmud.TwoCasesOfEqualStanding
open Catalog

def earlier : List String := ["מתני׳", "מי", "שהיה", "נשוי", "לשתי", "יתומו'", "קטנות", "ומת", "ובא", "יבם", "על", "הראשונה", "וחזר", "ובא", "על", "השניה", "או", "שבא", "אחיו", "על", "השניה"]
def later : List String := ["לא", "פסל", "את", "הראשונה", "וכן", "ב'", "חרשות"]

abbrev exhausted1908 (first second : Nat) := second ≤ first

theorem textualCase (a b : Nat) :
    (earlier.drop 16 = ["או","שבא","אחיו","על","השניה"] ∧ later.take 4 = ["לא","פסל","את","הראשונה"]) ∧
    ((exhausted1908 a b ∧ exhausted1908 b a) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold exhausted1908
  omega

theorem consequence (a b : Nat) :
    (later.take 4 = ["לא","פסל","את","הראשונה"] ∧ later.drop 4 = ["וכן","ב'","חרשות"]) ∧
    (exhausted1908 a a ∧ (exhausted1908 a b ∧ a ≠ b ↔ b < a)) := by
  refine ⟨by decide, ?_⟩
  unfold exhausted1908
  omega

end Talmud.TwoCasesOfEqualStanding
