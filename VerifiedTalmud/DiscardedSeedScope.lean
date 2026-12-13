import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:4:1-2. Rabbi Yohanan specifies pear seeds for the distinction between retaining and discarding teruma seeds.
MODEL: Restrict to the cited kinds. Consider two separately identifiable collections and count seeds still retained from each. No inference is drawn about a partial discard as a legal act.
-/
namespace Talmud.DiscardedSeedScope
open Catalog

def test (v : Person) (n d r : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (d≤n ∧ r+d=n)

theorem criterion (n d r : Nat) (h : test «rabbi-yochanan-b-napacha» n d r) :
    (0<r ↔ d<n) ∧ (r=0 ↔ d=n) := by
  simp [test] at * <;> omega

theorem boundary (n d r m k s : Nat) (h : test «rabbi-yochanan-b-napacha» n d r) (q : test «rabbi-yochanan-b-napacha» m k s) :
    test «rabbi-yochanan-b-napacha» (n+m) (d+k) (r+s) ∧ (r+s=0 ↔ d=n ∧ k=m) := by
  simp [test] at * <;> omega

end Talmud.DiscardedSeedScope
