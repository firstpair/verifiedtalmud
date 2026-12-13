import VerifiedTalmud.Catalog
/-! Taanit 24b:7–9 and Zevachim 116b:5. SOURCE: two messages
from the mother of King Shapur to Rava. MODEL: distinguish the requests
by their content and retain the same relation across prefixed spellings.
The identification is local to the two word sequences. -/
namespace Talmud.RoyalRequests
open Catalog

def rain : List String := ["איפרא", "הורמיז", "אימיה", "דשבור", "מלכא"]
def gift : List String := ["דאיפרא", "הורמיז", "אימיה", "דשבור", "מלכא"]

inductive Topic | rain | offering deriving DecidableEq
def maternal : List String → Option (Person × Person)
  | ["איפרא","הורמיז","אימיה","דשבור","מלכא"]
  | ["דאיפרא","הורמיז","אימיה","דשבור","מלכא"] => some («ifera-hurmiz»,«king-shapur»)
  | _ => none
def message (ws : List String) (p child target : Person) (t : Topic) :=
  maternal ws=some (p,child) ∧ target=«rava» ∧
    ((ws=rain ∧ t=.rain) ∨ (ws=gift ∧ t=.offering))

theorem mother : rain ≠ gift ∧ rain.tail=gift.tail ∧
    maternal rain=some («ifera-hurmiz»,«king-shapur») ∧ maternal gift=some («ifera-hurmiz»,«king-shapur») := by decide

theorem episodes :
    message rain «ifera-hurmiz» «king-shapur» «rava» .rain ∧ message gift «ifera-hurmiz» «king-shapur» «rava» .offering := by
  unfold message
  decide

theorem recipients (s : List String) (p k a : Person) (t : Topic)
    (h : message s p k a t) : p=«ifera-hurmiz» ∧ k=«king-shapur» ∧ a=«rava» := by
  rcases h with ⟨m,rfl,⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> simp_all [mother]

theorem content (s : List String) (t u : Topic)
    (h : message s «ifera-hurmiz» «king-shapur» «rava» t) (j : message s «ifera-hurmiz» «king-shapur» «rava» u) : t=u := by
  have d := mother.1
  unfold message at *
  grind

theorem notByPeople (f : Person → Person → Topic)
    (h : ∀ s p k a t, message s p k a t → f p a=t) :
    f «ifera-hurmiz» «rava»=.rain ∧ f «ifera-hurmiz» «rava»=.offering := by
  exact ⟨h _ _ _ _ _ episodes.1,h _ _ _ _ _ episodes.2⟩

theorem impossible : ¬∃ f : Person → Person → Topic,
    ∀ s p k a t, message s p k a t → f p a=t := by
  rintro ⟨f,h⟩
  have k := notByPeople f h
  exact absurd (k.1.symm.trans k.2) (by decide)

end Talmud.RoyalRequests
