import VerifiedTalmud.Catalog
/-! 49b:9–11. SOURCE Eleazar’s comparison and the three distinctions in the following baraita. MODELING the dimensions describe the stated scope, not a test for whether a particular act is virtuous. -/
namespace Talmud.KindnessDimensions
open Catalog

structure Scope where
  personal : Prop
  wealthy : Prop
  deceased : Prop

def fits (s : Scope) (labor rich dead : Prop) :=
  (labor → s.personal) ∧ (rich → s.wealthy) ∧ (dead → s.deceased)

def giving : Scope := ⟨False,False,False⟩
def kindness : Scope := ⟨True,True,True⟩

def wider (p : Person) (s t : Scope) :=
  p = «rabbi-elazar-b-pedat» ∧ (∀ a b c, fits t a b c → fits s a b c) ∧
  ∃ a b c, fits s a b c ∧ ¬ fits t a b c

theorem strictScope : wider «rabbi-elazar-b-pedat» kindness giving := by
  refine ⟨rfl,fun _ _ _ _ => ?_,True,False,False,?_,?_⟩ <;> simp [fits,kindness,giving]

theorem added (l r d : Prop) :
    fits kindness l r d ∧ ¬ fits giving l r d ↔ l ∨ r ∨ d := by
  simp [fits,kindness,giving]
  grind

theorem cannotReverse (s t : Scope) (h : wider «rabbi-elazar-b-pedat» s t) : ¬ wider «rabbi-elazar-b-pedat» t s := by
  obtain ⟨a,b,c,x,y⟩ := h.2.2
  exact fun e => y (e.2.1 _ _ _ x)

end Talmud.KindnessDimensions
