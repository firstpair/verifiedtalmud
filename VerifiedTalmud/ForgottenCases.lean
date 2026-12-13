import VerifiedTalmud.Catalog

/-! Temurah 16a:21–16b:6. A model of the information retained about
five cases. A possible original rule is indexed by an exceptional case,
either the single member or the single omission. "Guard" means taking
the union of all possibilities, not deciding what actually happened. -/
namespace Talmud.ForgottenCases
open Catalog

inductive Case where
  | offspring | substitute | ownerDied | atoned | aged
  deriving DecidableEq
open Case

def possibleForCommunity (c : Case) := c = atoned ∨ c = aged

def original (teacher : Person) (exceptional c : Case) :=
  (teacher = «rabbi-natan-habavli» ∧ c = exceptional) ∨
  (teacher = «rabbi-shimon-b-lakish» ∧ c ≠ exceptional)

def guard (teacher : Person) (admissible : Case → Prop) (c : Case) :=
  ∃ e, admissible e ∧ original teacher e c

theorem complementary (e c : Case) :
    original «rabbi-natan-habavli» e c ↔ ¬original «rabbi-shimon-b-lakish» e c := by
  have d : «rabbi-natan-habavli» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [original,d,Ne.symm d]

theorem natan (admissible : Case → Prop) (c : Case) :
    guard «rabbi-natan-habavli» admissible c ↔ admissible c := by
  have d : «rabbi-natan-habavli» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [guard,original,d]

theorem category_retained (e c : Case) :
    guard «rabbi-natan-habavli» (fun x => possibleForCommunity x ↔ possibleForCommunity e) c ↔
      (possibleForCommunity c ↔ possibleForCommunity e) := natan _ _

theorem two_losses (e : Case) :
    (∀ c, guard «rabbi-natan-habavli» (fun _ => True) c) ∧
    ¬∀ c, guard «rabbi-natan-habavli»
      (fun x => possibleForCommunity x ↔ possibleForCommunity e) c := by
  refine ⟨fun c => (natan _ c).mpr True.intro, fun h => ?_⟩
  have a := (category_retained _ _).mp (h atoned)
  have b := (category_retained _ _).mp (h offspring)
  exact (by unfold possibleForCommunity; decide : ¬possibleForCommunity offspring)
    (b.mpr (a.mp (.inl rfl)))

theorem two_omissions (admissible : Case → Prop) :
    (∀ c, guard «rabbi-shimon-b-lakish» admissible c) ↔
      ∃ e f, admissible e ∧ admissible f ∧ e ≠ f := by
  have d : «rabbi-shimon-b-lakish» ≠ «rabbi-natan-habavli» := by decide
  simp only [guard,original,d,false_and,false_or,true_and]
  constructor
  · intro h
    obtain ⟨e,he,_⟩ := h aged
    obtain ⟨f,hf,ne⟩ := h e
    exact ⟨e,f,he,hf,ne⟩
  · rintro ⟨e,f,he,hf,diff⟩ c
    by_cases ce : c = e
    · exact ⟨f,hf,ce.symm ▸ diff⟩
    · exact ⟨e,he,ce⟩

theorem distinguish (c : Case) :
    (guard «rabbi-shimon-b-lakish» possibleForCommunity c ∧
      ¬guard «rabbi-natan-habavli» possibleForCommunity c) ↔
      c = offspring ∨ c = substitute ∨ c = ownerDied := by
  have allCases := (two_omissions possibleForCommunity).mpr
    ⟨atoned,aged,.inl rfl,.inr rfl,by decide⟩
  rw [natan]
  cases c <;> simp [allCases,possibleForCommunity] <;> first | exact allCases _ | skip

theorem same_expansion (c : Case) :
    guard «rabbi-shimon-b-lakish» (fun _ => True) c ↔
      guard «rabbi-natan-habavli» (fun _ => True) c := by
  exact ⟨fun _ => (natan _ c).mpr True.intro,
    fun _ => (two_omissions _).mpr ⟨atoned,aged,True.intro,True.intro,by decide⟩ c⟩

theorem least_guard (p : Person) (a proposed : Case → Prop) :
    (∀ c, guard p a c → proposed c) ↔
      ∀ e, a e → ∀ c, original p e c → proposed c := by
  constructor
  · exact fun h e he c hc => h c ⟨e,he,hc⟩
  · rintro h c ⟨e,he,hc⟩
    exact h e he c hc

theorem no_communal_four (e : Case) :
    ¬∀ c, original «rabbi-shimon-b-lakish» e c → possibleForCommunity c := by
  intro h
  have forced : ∀ c, ¬possibleForCommunity c → c = e := by
    intro c no
    exact Classical.byContradiction fun k => no (h c (.inr ⟨rfl,k⟩))
  exact (by decide : offspring ≠ substitute)
    ((forced offspring (by unfold possibleForCommunity; decide)).trans
      (forced substitute (by unfold possibleForCommunity; decide)).symm)

theorem single_possible (e : Case) :
    (∀ c, original «rabbi-natan-habavli» e c → possibleForCommunity c) ↔
    e = atoned ∨ e = aged := by
  have d : «rabbi-natan-habavli» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [original,d,possibleForCommunity]

end Talmud.ForgottenCases
