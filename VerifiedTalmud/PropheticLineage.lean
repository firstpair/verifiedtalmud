import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 10b:15. Levi's tradition in 10b:13 places Amoz alongside Amaziah. Isaiah is called Amoz's son.
MODEL: lineage and sibling transmission are assumptions. Common descent through a relevant parent is stronger than mere siblinghood.
-/
namespace Talmud.PropheticLineage
open Catalog

def tradition (v x y : Person) :=
  v = «rabbi-levi» ∧ x = «amoz» ∧ y = «amaziah»

theorem propheticDescent (line : Person → Person → Prop)
    (chain : ∀ a b c, line a b → line b c → line a c)
    (kings : line «tamar» «king-david»)
    (dynasty : line «king-david» «amaziah»)
    (shared : ∀ a b, tradition «rabbi-levi» a b →
      line «king-david» b → line «king-david» a)
    (son : line «amoz» «isaiah») :
    line «tamar» «amoz» ∧ line «tamar» «isaiah» := by
  have a := chain _ _ _ kings (shared «amoz» _ ⟨rfl,rfl,rfl⟩ dynasty)
  exact ⟨a, chain _ _ _ a son⟩

theorem needBridge :
    ∃ line : Person → Person → Prop,
      (∀ a b c, line a b → line b c → line a c) ∧
      line «tamar» «king-david» ∧ line «king-david» «amaziah» ∧
      tradition «rabbi-levi» «amoz» «amaziah» ∧
      line «amoz» «isaiah» ∧ ¬ line «tamar» «isaiah» := by
  let left := fun p : Person => p = «tamar» ∨ p = «king-david» ∨ p = «amaziah»
  refine ⟨fun a b => left a → left b, fun _ _ _ h k => k ∘ h,
    fun _ => Or.inr (Or.inl rfl),fun _ => Or.inr (Or.inr rfl),⟨rfl,rfl,rfl⟩,?_,?_⟩
  · simp [left,«amoz»,«tamar»,«king-david»,«amaziah»]
  · simp [left,«isaiah»,«tamar»,«king-david»,«amaziah»]

end Talmud.PropheticLineage
