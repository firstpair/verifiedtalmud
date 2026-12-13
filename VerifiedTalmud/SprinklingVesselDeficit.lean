import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 7b:7. Rav Tahlifa son of Saul denies sanctification when neither vessel holds the required amount.
MODEL: No secure patronymic in the catalog. Test the two shortfalls against merely pooling the contents, ignoring other conditions.
-/
namespace Talmud.SprinklingVesselDeficit
open Catalog

def test (a b t : Nat) := a<t ∧ b<t

theorem criterion (a b t : Nat) (q : test a b t) :
    t≤a+b ↔ (t-a)+(t-b)≤t := by
  simp [test] at * <;> grind

theorem boundary (a b t : Nat) (q : test a b t) :
    a+b+2≤2*t ∧ (a+b+2=2*t ↔ a+1=t ∧ b+1=t) := by
  simp [test] at * <;> grind

end Talmud.SprinklingVesselDeficit
