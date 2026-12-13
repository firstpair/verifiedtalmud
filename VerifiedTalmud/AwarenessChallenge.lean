import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 68b:3-4. Munbaz accepts Rabbi Akiva’s extension of the analogy to awareness at the time of action. Akiva calls that intentional.
MODEL: Model necessary conditions on a proposed class of unwitting cases, without resolving what is unknown.
-/
namespace Talmud.AwarenessChallenge
open Catalog

def compatible (v : Person) (prior now inadvertent : Prop) :=
  if v=«munbaz» then inadvertent → prior ∧ now else inadvertent → ¬now

theorem overlap (a b c : Prop) :
    (compatible «munbaz» a b c ∧ compatible «rabbi-akiva» a b c) ↔ ¬c := by
  simp [compatible,«munbaz»,«rabbi-akiva»]; grind

theorem earlierOnly :
    (∃ a b : Prop, (True → a) ∧ compatible «rabbi-akiva» a b True ∧ ¬compatible «munbaz» a b True) := by
  exact ⟨True,False,by simp [compatible,«munbaz»,«rabbi-akiva»]⟩

end Talmud.AwarenessChallenge
