import VerifiedTalmud.Catalog
/-! 2b:13–16. Isolate the non-duplication argument for the time of the poor person’s meal. The earlier branch is explicitly assumed to coincide with Eliezer’s marker as in the Gemara. No astronomical time is assigned. -/
namespace Talmud.EveningOrdering
open Catalog

def different (a b : Person) (sabbath priest poor : Nat) :=
  a = «rabbi-eliezer-b-hyrcanus» ∧ b = «rabbi-yehoshua-b-hananyah» ∧ poor ≠ sabbath ∧ poor ≠ priest

theorem later (e p m : Nat) (h : different «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» e p m)
    (earlier : m < p → m = e) : p < m := by
  unfold different at h
  omega

theorem withoutIdentification (p : Nat) (h : 2 ≤ p) :
    ∃ e m, different «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» e p m ∧ e < m ∧ m < p := by
  exact ⟨0,1,⟨rfl,rfl,by decide,by omega⟩,by decide,by omega⟩

theorem equalityAlone (e p : Nat) (h : e < p) :
    ∃ m, m ≠ e ∧ (m < p → m = e) ∧ ¬ different «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» e p m := by
  exact ⟨p,by omega,by omega,by simp [different]⟩

end Talmud.EveningOrdering
