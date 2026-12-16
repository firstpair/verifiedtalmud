import VerifiedTalmud.Catalog
/-! 22b:16. Measure along a straight path in cubits. Reaching the obstruction does not count toward the four cubits required beyond it. The side route is considered when the available forward distance cannot meet the requirement. Assume that a suitable side route exists. -/
namespace Talmud.TheFourCubitAdvanceDuringPrayer
open Catalog

def words : List String := ["תניא", "אידך", "היה", "עומד", "בתפלה", "וראה", "צואה", "כנגדו", "מהלך", "לפניו", "עד", "שיזרקנה", "לאחוריו", "ד'", "אמות", "והתניא", "לצדדין", "ל\"ק", "הא", "דאפשר", "הא", "דלא", "אפשר"]

abbrev clearance153 (ahead walked : Nat) := ahead + 4 ≤ walked

theorem textualCase (a : Nat) :
    ((words.drop 8).take 7 = ["מהלך", "לפניו", "עד", "שיזרקנה", "לאחוריו", "ד'", "אמות"]) ∧
    (clearance153 a (a+4) ∧ ¬ clearance153 a (a+3)) := by
  refine ⟨by decide, ?_⟩
  unfold clearance153; omega

theorem consequence (available a : Nat) :
    ((words.drop 15).take 8 = ["והתניא", "לצדדין", "ל\"ק", "הא", "דאפשר", "הא", "דלא", "אפשר"]) ∧
    ((¬ ∃ w, w ≤ available ∧ clearance153 a w) ↔ available < a+4) := by
  refine ⟨by decide, ?_⟩
  unfold clearance153
  exact ⟨fun h => Nat.lt_of_not_ge (fun he => h ⟨a+4,he,Nat.le_refl _⟩), fun h ⟨_,hw,ha⟩ => (Nat.not_le_of_lt h) (Nat.le_trans ha hw)⟩

end Talmud.TheFourCubitAdvanceDuringPrayer
