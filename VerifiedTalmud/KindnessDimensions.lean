import VerifiedTalmud.CatalogAdditions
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

def attribution9 : List String := ["א\"ר", "אלעזר", "גדול", "העושה", "צדקה", "יותר", "מכל", "הקרבנות", "שנאמר", "(משלי", "כא,", "ג)", "עשה", "צדקה", "ומשפט", "נבחר", "לה'", "מזבח", "וא\"ר", "אלעזר", "גדולה", "גמילות", "חסדים", "יותר", "מן", "הצדקה", "שנאמר", "(הושע", "י,", "יב)", "זרעו", "לכם", "לצדקה", "וקצרו", "לפי", "חסד", "אם", "אדם", "זורע", "ספק", "אוכל", "ספק", "אינו", "אוכל", "אדם", "קוצר", "ודאי", "אוכל"]

def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((attribution9.drop 27).take 3 = ["(הושע", "י,", "יב)"]) else
  false

theorem strictScope : (participant «hoshea-(the-prophet)» = true) ∧
    (wider «rabbi-elazar-b-pedat» kindness giving) := by
  refine ⟨by decide, ?_⟩
  refine ⟨rfl,fun _ _ _ _ => ?_,True,False,False,?_,?_⟩ <;> simp [fits,kindness,giving]

theorem added (l r d : Prop) :
    fits kindness l r d ∧ ¬ fits giving l r d ↔ l ∨ r ∨ d := by
  simp [fits,kindness,giving]
  grind

theorem cannotReverse (s t : Scope) (h : wider «rabbi-elazar-b-pedat» s t) : (participant «hoshea-(the-prophet)» = true) ∧
    (¬ wider «rabbi-elazar-b-pedat» t s) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨a,b,c,x,y⟩ := h.2.2
  exact fun e => y (e.2.1 _ _ _ x)

end Talmud.KindnessDimensions
