import VerifiedTalmud.Catalog

namespace Talmud.MeritPostponement
open Catalog
set_option autoImplicit false

def delay (p : Person) (y : Nat) := p=«nebuchadnezzar» ∧ 12*y=12 ∨ p=«amnon» ∧ y=2 ∨ p=«ahab» ∧ y=3

theorem gradient (x y z : Nat) (a : delay «nebuchadnezzar» x) (b : delay «amnon» y) (c : delay «ahab» z) : x<y ∧ y<z ∧ x+z=2*y := by
  have : «nebuchadnezzar» ≠ «amnon» := by decide
  have : «nebuchadnezzar» ≠ «ahab» := by decide
  have : «amnon» ≠ «nebuchadnezzar» := by decide
  have : «amnon» ≠ «ahab» := by decide
  have : «ahab» ≠ «nebuchadnezzar» := by decide
  have : «ahab» ≠ «amnon» := by decide
  unfold delay at *
  grind

theorem classify (q : Person) (y : Nat) (a : delay q y) : (y<2 ↔ q=«nebuchadnezzar») ∧ (y>2 ↔ q=«ahab») := by
  have : «nebuchadnezzar» ≠ «amnon» := by decide
  have : «nebuchadnezzar» ≠ «ahab» := by decide
  have : «amnon» ≠ «nebuchadnezzar» := by decide
  have : «amnon» ≠ «ahab» := by decide
  have : «ahab» ≠ «nebuchadnezzar» := by decide
  have : «ahab» ≠ «amnon» := by decide
  unfold delay at *
  grind

end Talmud.MeritPostponement
