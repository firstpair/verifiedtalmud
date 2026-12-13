import VerifiedTalmud.Catalog
/-! 15a:9. The paired example in Akiva’s interpretation as related by Aher. Account separately for the two destinations. -/
namespace Talmud.DoublePortions
open Catalog

def shares (speaker : Person) (pairs first second : Nat) :=
  speaker = «rabbi-akiva» ∧ first = pairs + pairs ∧ second = pairs + pairs

theorem total (n a b : Nat) (h : shares «rabbi-akiva» n a b) : a = b ∧ a + b = 4 * n := by
  simp [shares] at h
  omega

theorem inverseCount (a b n m : Nat) (h : shares «rabbi-akiva» n a b) (k : shares «rabbi-akiva» m a b) : n = m := by
  simp [shares] at h k
  omega

end Talmud.DoublePortions
