import VerifiedTalmud.Catalog
/-! Kiddushin 32a:1–5 and Jerusalem Kiddushin 1:7:5, Peah 1:1:28.
MODEL: two accounts record direct spending and earnings forgone in
whole units. Assume no other costs or reimbursement. -/
namespace Talmud.HonorCosts
open Catalog

def expense (p : Person) (food lost son father : Nat) :=
  (p = «rav-yehudah-b-yechezkel» ∧ son = food + lost ∧ father = 0) ∨
  ((p = «rebbi-nathan-b-hoshaiah» ∨ p = «rav-huna-b-chiya») ∧ son = lost ∧ father = food)

theorem total (p : Person) (f l s a : Nat) (h : expense p f l s a) :
    s + a = f + l := by unfold expense at h; rcases h with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
theorem distribution (f l s a : Nat) :
    (expense «rav-yehudah-b-yechezkel» f l s a ↔ s = f+l ∧ a = 0) ∧
    (expense «rebbi-nathan-b-hoshaiah» f l s a ↔ s = l ∧ a = f) ∧
    (expense «rav-huna-b-chiya» f l s a ↔ s = l ∧ a = f) := by
  simp [expense,show «rav-yehudah-b-yechezkel» ≠ «rebbi-nathan-b-hoshaiah» by decide,
    show «rav-yehudah-b-yechezkel» ≠ «rav-huna-b-chiya» by decide,
    show «rebbi-nathan-b-hoshaiah» ≠ «rav-yehudah-b-yechezkel» by decide,
    show «rav-huna-b-chiya» ≠ «rav-yehudah-b-yechezkel» by decide]

theorem parallel (f l s a : Nat) :
    expense «rav-huna-b-chiya» f l s a ↔ expense «rebbi-nathan-b-hoshaiah» f l s a :=
  (distribution f l s a).2.2.trans (distribution f l s a).2.1.symm

theorem shared_cost (f l : Nat) :
    (∀ p, p = «rav-yehudah-b-yechezkel» ∨ p = «rebbi-nathan-b-hoshaiah» →
      ∃ s a, expense p f l s a ∧ 0 < s) ↔ 0 < l := by
  constructor
  · intro h
    obtain ⟨s,a,k,u⟩ := h _ (.inr rfl)
    exact ((distribution f l s a).2.1.mp k).1 ▸ u
  · intro h p hp
    rcases hp with rfl|rfl
    · exact ⟨_,_,.inl ⟨rfl,rfl,rfl⟩,by omega⟩
    · exact ⟨_,_,.inr ⟨.inl rfl,rfl,rfl⟩,h⟩

theorem indistinguishable (f l : Nat) :
    (∃ s a, expense «rav-yehudah-b-yechezkel» f l s a ∧
      expense «rebbi-nathan-b-hoshaiah» f l s a) ↔ f = 0 := by
  simp only [(distribution _ _ _ _).1,(distribution _ _ _ _).2.1]
  constructor
  · rintro ⟨s,a,h,k⟩; omega
  · rintro rfl; exact ⟨l,0,⟨by omega,rfl⟩,rfl,rfl⟩

theorem infer_lost (f s : Nat) :
    (∃ l a, expense «rav-yehudah-b-yechezkel» f l s a) ↔ f ≤ s := by
  simp only [(distribution _ _ _ _).1]
  constructor
  · rintro ⟨l,a,h,k⟩; omega
  · intro h; exact ⟨s-f,0,by omega,rfl⟩

-- A supplement paid from the poor tithe cannot discharge the basic debt.
def supplement (need meal tithe : Nat) := tithe ≤ meal ∧ need ≤ meal - tithe
def reproach (p : Person) (tithe : Nat) := p = «rabbi-yehudah-b-ilai» ∧ 0 < tithe

theorem objection (n m t : Nat) :
    (supplement n m t ∧ reproach «rabbi-yehudah-b-ilai» t) ↔ 0 < t ∧ n+t ≤ m := by
  simp [supplement,reproach]; omega

theorem room (n m : Nat) :
    (∃ t, supplement n m t ∧ reproach «rabbi-yehudah-b-ilai» t) ↔ n < m := by
  simp only [objection]
  constructor
  · rintro ⟨t,h⟩; omega
  · intro h; exact ⟨1,by omega,by omega⟩
end Talmud.HonorCosts
