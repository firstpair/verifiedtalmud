import VerifiedTalmud.Catalog
import VerifiedTalmud.Balaam

/-!
SOURCE: Avodah Zarah 4a:19. The duration and Balaam's exceptional recognition are distinct claims.
MODEL: Count integer clock scales representing a positive moment. Expertise remains conditional on an actual occurrence.
-/
namespace Talmud.MomentResolution
open Catalog

open Balaam

def readable (p : Person) (h a : Nat) (event : Option Nat) :=
  0 < a ∧ Balaam.measure .avodah h a ∧ canIdentify p event

theorem resolution (h : Nat) (e : Option Nat) :
    (∃ a, readable «balaam» h a e) ↔ (0 < h ∧ 53848 ∣ h ∧ e ≠ none) := by
  cases e with
  | none => simp [readable, canIdentify]
  | some n =>
    simp [readable, canIdentify, expert, Balaam.measure]
    constructor
    · rintro ⟨a,hp,ha⟩; exact ⟨by omega,a,ha⟩
    · rintro ⟨hp,a,ha⟩; exact ⟨a,by omega,ha⟩

theorem shorter (p : Person) (e : Option Nat) (h b a : Nat)
    (ha : readable p h a e) (hb : Balaam.measure .berakhot h b) :
    p = «balaam» ∧ b < a ∧ 7361*b = 6731*a := by
  have hp := ha.1
  have he := ha.2.1
  simp [Balaam.measure] at he
  exact ⟨ha.2.2.1, (two_lengths h b a (by omega) hb ha.2.1).2⟩

end Talmud.MomentResolution
