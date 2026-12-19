import VerifiedTalmud.Catalog
/-! 81a:12. Assume two whole-day assignments. The promise supplies compensation even when the days differ. Simultaneous service by the owner supplies the objection. In Rav Pappa’s example each duty starts on a different day. Neither owner is already guarding in the corresponding period of the other party. -/
namespace Talmud.ReciprocalGuardingOnSeparateDays
open Catalog

def words : List String := ["שמור", "לי", "ואשמור", "לך", "שומר", "שכר", "ואמאי", "שמירה", "בבעלים", "היא", "א\"ר", "פפא", "דאמר", "ליה", "שמור", "לי", "היום", "ואשמור", "לך", "למחר"]

def ownerServing (today other : Nat) := today = other
def paidWithoutOverlap (day other : Nat) (promised : Bool) := promised = true ∧ ¬ ownerServing day other

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 2 = ["א\"ר", "פפא"]) else
  false

theorem textualCase (x y : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["שמור", "לי", "ואשמור", "לך", "שומר", "שכר"] ∧
     (words.drop 6).take 4 = ["ואמאי", "שמירה", "בבעלים", "היא"]) ∧
    ((¬ paidWithoutOverlap x y true ↔ x = y) ∧ (paidWithoutOverlap x y true ↔ paidWithoutOverlap y x true)) := by
  refine ⟨by decide, ?_⟩
  simp [paidWithoutOverlap, ownerServing, eq_comm]

theorem consequence (t : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 6 = ["שמור", "לי", "היום", "ואשמור", "לך", "למחר"]) ∧
    (paidWithoutOverlap t (t+1) true ∧ paidWithoutOverlap (t+1) t true) := by
  refine ⟨by decide, ?_⟩
  simp [paidWithoutOverlap, ownerServing]

end Talmud.ReciprocalGuardingOnSeparateDays
