import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 5:3:1-2. The Gemara derives a third-party courtyard exception from the produce and visiting ox.
MODEL: Compare unauthorized produce harmed by the resident or a visiting animal. Count the converse injury claims against the produce owner in these two classes.
-/
namespace Talmud.CourtyardStanding
open Catalog

def claims (resident visiting exempt liable : Nat) := liable=resident ∧ exempt+liable=resident+visiting

theorem criterion (r v e l : Nat) (h : claims r v e l) :
    e=v ∧ (e>l ↔ v>r) := by
  simp [claims] at * <;> grind

theorem boundary (r v e l k : Nat) (h : claims r v e l) :
    claims (r+k) (v-k) (e-k) (l+k) ∧ e-k+(l+k)=e+l ↔ k≤v := by
  simp [claims] at * <;> grind

end Talmud.CourtyardStanding
