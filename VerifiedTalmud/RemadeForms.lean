import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 96b:3-4. Rav Pappa compares earth and bricks with silver and coins. Remaking a form produces a fresh instance.
MODEL: Encode raw stock by zero and finished instances by positive serials. A later remaking uses a fresh larger serial. Test identity on return, without extending the rule to other materials.
-/
namespace Talmud.RemadeForms
open Catalog

def survives (v : Person) (original afterReturn : Nat) :=
  v=«rav-pappa» ∧ original=afterReturn
def similar (a b : Nat) := (a=0 ↔ b=0)

theorem test (i j : Nat) (s : similar i j) (newForm : i>0 → i<j) :
    survives «rav-pappa» i j ↔ i=0 := by
  unfold similar at s; simp [survives]; omega

theorem impossibility :
    ¬∃ f : Prop → Prop, ∀ a b, (survives «rav-pappa» a b ↔ f (similar a b)) := by
  rintro ⟨f,h⟩; have a:=h 0 0; have b:=h 1 2; simp [survives,similar] at a b; exact b a

end Talmud.RemadeForms
