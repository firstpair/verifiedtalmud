import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 10:2:4. Zeira permits Havdalah with shekhar. The passage contrasts travel to hear Kiddush.
MODEL: places carry nonnegative travel costs. Compare access to wine and the permitted substitute only, without addressing the distinct communal custom in 10:2:5.
-/
namespace Talmud.BeverageAccess
open Catalog

def reachable {X : Type} (v : Person) (cost : X → Nat) (wine other : X → Prop)
    (havdalah : Prop) (budget : Nat) :=
  v = «rav-zera» ∧ ∃ x, cost x ≤ budget ∧ (wine x ∨ (havdalah ∧ other x))

theorem extraAccess {X : Type} (c : X → Nat) (w o : X → Prop) (b : Nat) :
    (reachable «rav-zera» c w o True b ∧ ¬reachable «rav-zera» c w o False b) ↔
      (∃ x, c x ≤ b ∧ o x) ∧ (∀ y, w y → b < c y) := by
  simp [reachable]
  grind

theorem equalityAtAllCosts {X : Type} (c : X → Nat) (w o : X → Prop) :
    (∀ b, reachable «rav-zera» c w o True b → reachable «rav-zera» c w o False b) ↔
      (∀ x, o x → ∃ y, w y ∧ c y ≤ c x) := by
  constructor
  · intro h x hx
    obtain ⟨_,y,cy,wy⟩ := h (c x) ⟨rfl,x,Nat.le_refl _,Or.inr ⟨trivial,hx⟩⟩
    exact ⟨y,wy.resolve_right (fun k => k.1),cy⟩
  · rintro h b ⟨_,x,cx,hx|hx⟩
    · exact ⟨rfl,x,cx,Or.inl hx⟩
    · obtain ⟨y,wy,cy⟩ := h x hx.2
      exact ⟨rfl,y,Nat.le_trans cy cx,Or.inl wy⟩

end Talmud.BeverageAccess
