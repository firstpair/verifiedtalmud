import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:9:2. Yohanan’s example distinguishes unknown paternity from uncertainty about priestly class.
MODEL: Possible fathers indexed by natural numbers. Test unanimity of class without uniqueness of the individual.
-/
namespace Talmud.PaternityAndClass
open Catalog

def knownClass (v : Person) (possible priest : Nat → Prop) :=
  v=«rabbi-yochanan-b-napacha» ∧ ∀ i, possible i → priest i

theorem ambiguity (p c : Nat → Prop) (h : knownClass «rabbi-yochanan-b-napacha» p c)
    (a b : Nat) (ha : p a) (hb : p b) (ab : a≠b) :
    c a ∧ c b ∧ ¬∃ i, ∀ j, p j ↔ j=i := by
  refine ⟨h.2 a ha,h.2 b hb,?_⟩
  rintro ⟨i,k⟩; exact ab (((k a).mp ha).trans ((k b).mp hb).symm)

theorem addCandidate (p c : Nat → Prop) (k : Nat) :
    knownClass «rabbi-yochanan-b-napacha» (fun i => p i ∨ i=k) c ↔
      knownClass «rabbi-yochanan-b-napacha» p c ∧ c k := by
  simp [knownClass]; grind

end Talmud.PaternityAndClass
