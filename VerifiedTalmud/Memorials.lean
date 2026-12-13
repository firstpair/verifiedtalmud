import VerifiedTalmud.Catalog

namespace Talmud.Memorials
open Catalog

/- SOURCE: Jerusalem Shekalim 2:5:1. For money raised specifically
for one burial, track only the remaining balance. The pooled
collection for the dead has a separate rule. Model each opinion
as assigning that entire balance to one account. -/
inductive Account where | heirs | reserve | monument
  deriving DecidableEq
open Account

def destination (p : Option Person) (a : Account) :=
  (p = none ∧ a = heirs) ∨ (p = some «rabbi-meir» ∧ a = reserve) ∨
  (p = some «rabbi-natan-habavli» ∧ a = monument)

def ledger (a : Account) (raised used : Nat) (k : Account) :=
  if k = a then raised - used else 0

theorem balanced (a : Account) (raised used : Nat) (h : used ≤ raised) :
    let f := ledger a raised used
    used + f heirs + f reserve + f monument = raised := by
  cases a <;> simp [ledger] <;> omega

theorem positive_balance (a b : Account) (raised used : Nat) :
    ledger a raised used = ledger b raised used ↔ a = b ∨ raised ≤ used := by
  constructor
  · intro h
    have v := congrFun h a
    by_cases e : a = b
    · exact Or.inl e
    · simp [ledger,e] at v
      exact Or.inr (by omega)
  · rintro (rfl | h)
    · rfl
    · funext k
      simp [ledger,Nat.sub_eq_zero_of_le h]

theorem rival_accounts (a b : Account)
    (h : destination (some «rabbi-meir») a)
    (k : destination (some «rabbi-natan-habavli») b)
    (raised used : Nat) (surplus : used < raised) :
    ledger a raised used ≠ ledger b raised used ∧
    ledger a raised used ≠ ledger heirs raised used ∧
    ledger b raised used ≠ ledger heirs raised used := by
  have ne : «rabbi-meir» ≠ «rabbi-natan-habavli» := by decide
  simp [destination,ne,Ne.symm ne] at h k
  simp [positive_balance,h,k,Nat.not_le_of_lt surplus]

/- 2:5:2. The question about a discovery of private resources
is not a final ruling. Model the suggested extension and one
possible restrictive donor intent. No alternative destination
is specified by the objection. -/
def suggestion (speaker : Person) (raised used paidToHeirs : Nat) :=
  speaker = «rabbi-yirmeyah» ∧ paidToHeirs = raised - used

def objection (speaker : Person) (exclusive : Bool) (paidToHeirs : Nat) :=
  speaker = «rebbi-idi-from-hotra» ∧ (exclusive = true → paidToHeirs = 0)

theorem exact_conflict (raised used payment : Nat) (exclusive : Bool)
    (h : suggestion «rabbi-yirmeyah» raised used payment) :
    ¬ objection «rebbi-idi-from-hotra» exclusive payment ↔
    exclusive = true ∧ used < raised := by
  simp [objection,h.2] <;> omega

theorem intent_unobserved (raised used payment : Nat)
    (h : suggestion «rabbi-yirmeyah» raised used payment) (k : used < raised) :
    objection «rebbi-idi-from-hotra» false payment ∧
    ¬ objection «rebbi-idi-from-hotra» true payment := by
  exact ⟨⟨rfl,by simp⟩,(exact_conflict _ _ _ _ h).mpr ⟨rfl,k⟩⟩

/- 2:5:3. Hebrew joins monument and perfume with vav. English
uses "or". Keep the stronger conjunction and inclusive alternative
separate. Compare them to Rabban Shimon ben Gamliel's statement
only on the assumption that both statements govern the same case. -/
def uses (speaker : Person) (both memorial perfume : Bool) :=
  speaker = «rabbi-natan-habavli» ∧
    (if both then memorial = true ∧ perfume = true
     else memorial = true ∨ perfume = true)

def remembrance (speaker : Person) (righteous memorial : Bool) :=
  speaker = «rabban-shimon-b-gamliel-(ii)» ∧ (righteous = true → memorial = false)

theorem wording (m p : Bool) :
    (uses «rabbi-natan-habavli» false m p ∧ ¬ uses «rabbi-natan-habavli» true m p) ↔
    m ≠ p := by
  cases m <;> cases p <;> simp [uses]

theorem joint_solution (both m p : Bool) :
    (uses «rabbi-natan-habavli» both m p ∧
      remembrance «rabban-shimon-b-gamliel-(ii)» true m) ↔
      both = false ∧ m = false ∧ p = true := by
  cases both <;> cases m <;> cases p <;> simp [uses,remembrance]

theorem existence (both righteous : Bool) :
    (∃ m p, uses «rabbi-natan-habavli» both m p ∧
      remembrance «rabban-shimon-b-gamliel-(ii)» righteous m) ↔
      both = false ∨ righteous = false := by
  cases righteous
  · exact ⟨fun _ => Or.inr rfl,fun _ => ⟨true,true,by cases both <;> simp [uses,remembrance]⟩⟩
  · constructor
    · rintro ⟨m,p,h⟩
      exact Or.inl ((joint_solution _ _ _).mp h).1
    · rintro (rfl | h)
      · exact ⟨false,true,(joint_solution _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩
      · contradiction

end Talmud.Memorials
