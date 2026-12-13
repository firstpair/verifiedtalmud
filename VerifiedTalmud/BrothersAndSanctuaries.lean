import VerifiedTalmud.Catalog

namespace Talmud.BrothersAndSanctuaries
open Catalog

/- SOURCE: Megillah 16b:2.
MODELING: Count distinct sanctuary losses in Rabbi Elazar's interpretation, two future Temples in Benjamin's portion and Shiloh in Joseph's. The numbers count subjects of mourning. -/

def account (p : Person) (josephTears : Nat) (benjaminTears : Nat) (total : Nat) := p=«rabbi-elazar-b-pedat» ∧ josephTears=2 ∧ benjaminTears=1 ∧ total=josephTears+benjaminTears

theorem combinedMourning (josephTears : Nat) (benjaminTears : Nat) (total : Nat) : account «rabbi-elazar-b-pedat» josephTears benjaminTears total → total=3 ∧ total<2*josephTears := by
  unfold account at *
  grind

theorem asymmetricPairing (josephTears : Nat) (benjaminTears : Nat) (total : Nat) : account «rabbi-elazar-b-pedat» josephTears benjaminTears total → josephTears=benjaminTears+1 ∧ total-2*benjaminTears=1 := by
  unfold account at *
  grind

end Talmud.BrothersAndSanctuaries
