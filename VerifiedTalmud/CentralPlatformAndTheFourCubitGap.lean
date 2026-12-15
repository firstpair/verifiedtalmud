import VerifiedTalmud.Catalog
/-! 4a:12–13. Assume the platform corrects the height and the same gap on each side. Use a positive number of units per cubit. Measure a uniform widening in the same units, starting below the threshold. -/
namespace Talmud.CentralPlatformAndTheFourCubitGap
open Catalog

def paragraph12 : List String := ["היתה", "גבוהה", "מכ'", "אמה", "ובנה", "איצטבא", "באמצעיתה", "אם", "יש", "משפת", "איצטבא", "ולדופן", "ארבע", "אמות", "לכל", "רוח", "ורוח", "פסולה", "פחות", "מארבע", "אמות", "כשרה"]
def paragraph13 : List String := ["מאי", "קא", "משמע", "לן", "דאמרינן", "דופן", "עקומה", "היינו", "הך"]

def words : List String := paragraph12 ++ paragraph13
abbrev closeEnough (gap scale : Nat) : Prop := gap < 4 * scale

theorem textualCase (u : Nat) :
    ((words.drop 0).take 7 = ["היתה", "גבוהה", "מכ'", "אמה", "ובנה", "איצטבא", "באמצעיתה"] ∧
     (words.drop 12).take 10 = ["ארבע", "אמות", "לכל", "רוח", "ורוח", "פסולה", "פחות", "מארבע", "אמות", "כשרה"]) ∧
    (0 < u → closeEnough (4*u-1) u ∧ ¬ closeEnough (4*u) u) := by
  refine ⟨by decide, ?_⟩
  unfold closeEnough; omega

theorem consequence (d u n : Nat) :
    ((words.drop 18).take 4 = ["פחות", "מארבע", "אמות", "כשרה"] ∧
     (words.drop 26).take 3 = ["דאמרינן", "דופן", "עקומה"]) ∧
    (closeEnough d u → (closeEnough (d+n) u ↔ n < 4*u-d)) := by
  refine ⟨by decide, ?_⟩
  unfold closeEnough; omega

end Talmud.CentralPlatformAndTheFourCubitGap
