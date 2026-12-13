import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 38a:8-9. Rabbi Eliezer concedes the half-day restriction but distinguishes successive sanctities.
MODEL: Four half-day slots with abstract direction labels. Compare constancy inside each day with a single global constancy condition, solely as a test of the proposed analogy.
-/
namespace Talmud.SanctityBlocks
open Catalog

def consistent (v : Person) (a b c d : Nat) :=
  v=«rabbi-eliezer-b-hyrcanus» ∧ a=b ∧ c=d

theorem gap (a b c d : Nat) (k : consistent «rabbi-eliezer-b-hyrcanus» a b c d) :
    ¬(a=b ∧ b=c ∧ c=d) ↔ a≠d := by
  unfold consistent at k; omega

theorem phase (a b c d : Nat) (k : consistent «rabbi-eliezer-b-hyrcanus» a b c d) :
    consistent «rabbi-eliezer-b-hyrcanus» b c d a ↔ a=c := by
  simp [consistent] at *; omega

end Talmud.SanctityBlocks
