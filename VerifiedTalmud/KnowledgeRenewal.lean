import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 1:2:2. Rabbi's reading supplies prior knowledge and renewed knowledge. The Mishnah in 1:2:1 requires forgetting between them.
MODEL: sample knowledge at successive times, with a lapse at some interior point. Test the effect of recording endpoints alone.
-/
namespace Talmud.KnowledgeRenewal
open Catalog

def pattern (v : Person) (known : Nat → Prop) (n : Nat) :=
  v = «rabi» ∧ known 0 ∧ known n ∧ ∃ t, 0<t ∧ t<n ∧ ¬known t

theorem minimumSpan (n : Nat) :
    (∃ k, pattern «rabi» k n) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨k,_,_,_,t,_,_,_⟩
    omega
  · intro h
    exact ⟨fun i => i≠1,rfl,by omega,by omega,1,by omega,by omega,by simp⟩

theorem laterRecognition (k : Nat → Prop) (n m : Nat)
    (h : pattern «rabi» k n) (later : n≤m) :
    pattern «rabi» k m ↔ k m := by
  obtain ⟨_,p,_,i,hi,b,u⟩ := h
  exact ⟨fun t => t.2.2.1,fun q => ⟨rfl,p,q,i,hi,by omega,u⟩⟩

theorem endpointsInsufficient (n : Nat) (h : 2 ≤ n) :
    ∃ a b, (a 0 ↔ b 0) ∧ (a n ↔ b n) ∧ pattern «rabi» a n ∧ ¬pattern «rabi» b n := by
  obtain ⟨k,j⟩ := (minimumSpan n).mpr h
  exact ⟨k,fun _ => True,iff_true_intro j.2.1,iff_true_intro j.2.2.1,j,by simp [pattern]⟩

end Talmud.KnowledgeRenewal
