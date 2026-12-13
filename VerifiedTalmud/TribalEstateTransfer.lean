import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 147a:6. Rabbi explains intertribal passage through the daughter whose son or husband may inherit.
MODEL: Represent tribes by indices and compare each succession route separately with the original tribe. No rule about priority assumed.
-/
namespace Talmud.TribalEstateTransfer
open Catalog

def test (v : Person) (throughSon : Prop) (original son husband : Nat) := v=«rabi» ∧ (throughSon ∧ son≠original ∨ ¬throughSon ∧ husband≠original)

theorem criterion (o s h : Nat) :
    ¬test «rabi» True o s h ∧ ¬test «rabi» False o s h ↔ s=o ∧ h=o := by
  simp [test] at * <;> grind

theorem boundary (s h : Nat) :
    (∀ o, test «rabi» True o s h ↔ test «rabi» False o s h) ↔ s=h := by
  constructor
  · intro k
    simpa [test,eq_comm] using k s
  · intro h o
    simp [test,h]

end Talmud.TribalEstateTransfer
