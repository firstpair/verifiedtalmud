import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 11:2:5. Rabbi Yohanan reads the exemptions in two purpose-dependent cases as permission.
MODEL: Compare the two pairs only. The first flags indicate making an opening and obtaining a medicinal benefit as opposed to the respective exempt purposes. The last two indicate permission.
-/
namespace Talmud.PermittedPurposePair
open Catalog

def test (v : Person) (o m a b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((a ↔ ¬o) ∧ (b ↔ ¬m))

theorem criterion (o m a b : Prop) (q : test «rabbi-yochanan-b-napacha» o m a b) :
    (a ↔ b) ↔ (o ↔ m) := by
  simp [test] at * <;> grind

theorem boundary (o m a b : Prop) (q : test «rabbi-yochanan-b-napacha» o m a b) :
    test «rabbi-yochanan-b-napacha» (¬o) m (¬a) b ∧ ¬test «rabbi-yochanan-b-napacha» (¬o) m a (¬b) := by
  simp [test] at * <;> grind

end Talmud.PermittedPurposePair
