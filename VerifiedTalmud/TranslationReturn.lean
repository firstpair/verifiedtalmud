import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 3a:8. The forgotten translation was reestablished.
MODEL: discrete dates and a single intervening loss of transmission.
This is a consistency test, not an assertion of historical dates.
-/
namespace Talmud.TranslationReturn
open Catalog

def restore (agent : Person) (prior forgotten later : Nat) :=
  agent = «onkelos» ∧ prior < forgotten ∧ forgotten < later

theorem interval (p r : Nat) :
    (∃ f, restore «onkelos» p f r) ↔ p+2 ≤ r := by
  simp [restore]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨p+1,by omega⟩

theorem twoPossibilities (p r : Nat) :
    (∃ f g, restore «onkelos» p f r ∧ restore «onkelos» p g r ∧ f ≠ g) ↔ p+3 ≤ r := by
  simp [restore]
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  · exact fun h => ⟨p+1,by omega,p+2,by omega⟩

theorem earlierWitness (p f r : Nat) (h : restore «onkelos» p f r)
    (attested : Nat → Prop) (old : attested p) :
    ¬∀ t, attested t → r ≤ t := by
  intro first
  have := first p old
  unfold restore at h
  omega

end Talmud.TranslationReturn
