import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 1:4:2. Rabbi on the distinguished member and the concluding
objection to counting ineligible appointees.
MODEL: the president is a separate presence requirement. Count seventy
other seats and permit substitution for ordinary vacancies only.
-/
namespace Talmud.SeniorQuorum
open Catalog

def ready (v : Person) (president : Prop) (eligible substitutes : Nat) :=
  v = «rabi» ∧ president ∧ 70 ≤ eligible + substitutes

theorem required (p : Prop) (n s : Nat) :
    ready «rabi» p n s ↔ p ∧ 70-n ≤ s := by
  simp [ready]
  omega

theorem irreplaceable (p : Prop) (n : Nat) :
    (¬∃ s, ready «rabi» p n s) ↔ ¬p := by
  constructor
  · exact fun h hp => h ⟨70,⟨rfl,hp,by omega⟩⟩
  · exact fun h ⟨_,r⟩ => h r.2.1

theorem ignored (missing extra : Nat) (h : missing ≤ 70) :
    ready «rabi» True (70-missing) extra ↔ missing ≤ extra := by
  simp [ready]
  omega

theorem rosterNotEnough :
    ¬∃ rule : Nat → Prop, ∀ n k, rule (n+k) ↔ ready «rabi» True n 0 := by
  rintro ⟨f,h⟩
  have a := h 70 0
  have b := h 69 1
  simp [ready] at a b
  exact b a

end Talmud.SeniorQuorum
