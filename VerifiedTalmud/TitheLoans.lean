import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Gittin 3:7:1–5. A farmer advances money and
credits the value of the recipient's share against the debt.
DISPUTE: Immi and Zeira on a later request by a debtor. Hiyya
bar Uqba reports which status passes to heirs. The following
names are left unresolved because Guggenheimer n.139a questions
whether "in the name of" was originally "son of". Rav and
Rabbi Yohanan differ about collection on a witnessed oral loan.
MODELING: Keep three questions separate: a later request, authority
to continue after death, and collection against inherited property.
The arithmetic of credits uses whole value units, with no extra
credit beyond the remaining balance. It does not price produce.
-/

namespace Talmud.TitheLoans
open Catalog

/-- A living priest or Levite has now requested the arrangement.
Only the farmer's own produce is considered. -/
def allows (p : Person) (atLoan : Prop) :=
  (p = «rabbi-ammi» ∧ atLoan) ∨ p = «rav-zera»

def credit (p : Person) (atLoan : Prop) (balance share n : Nat) :=
  (allows p atLoan ∧ n = min balance share) ∨ (¬ allows p atLoan ∧ n = 0)

theorem monetary_gap (a : Prop) (b s i z : Nat)
    (hi : credit «rabbi-ammi» a b s i) (hz : credit «rav-zera» a b s z) :
    i ≤ z ∧ (i ≠ z ↔ ¬ a ∧ 0 < b ∧ 0 < s) := by
  simp [credit, allows, «rabbi-ammi», «rav-zera»] at hi hz
  grind

theorem exhausted (a : Prop) (b s i : Nat) (h : credit «rabbi-ammi» a b s i) :
    i = b ↔ b = 0 ∨ (a ∧ b ≤ s) := by
  simp [credit, allows, «rabbi-ammi», «rav-zera»] at h
  grind

theorem successive_credits (a : Prop) (b s t x y : Nat)
    (h : credit «rav-zera» a b s x) (k : credit «rav-zera» a (b-x) t y) :
    credit «rav-zera» a b (s+t) (x+y) ∧ b-x-y = b-(s+t) := by
  simp [credit, allows] at h k ⊢
  omega

/-- Status denotes entitlement to the relevant gift. "poor" identifies
a personal qualification, including a separately poor heir. -/
inductive Status where
  | priest | levite | poor | other
  deriving DecidableEq
open Status

def continues (reporter : Person) (original heir : Status) (court consent : Prop) :=
  reporter = «rebbi-hiyya-b-uqba» ∧ (original = priest ∨ original = levite) ∧
    heir = original ∧ (court ∨ consent)

theorem court_effect (o h : Status) (permission : Prop) :
    (continues «rebbi-hiyya-b-uqba» o h True permission ∧
     ¬ continues «rebbi-hiyya-b-uqba» o h False permission) ↔
      (o = priest ∨ o = levite) ∧ h = o ∧ ¬ permission := by
  simp [continues]
  grind

theorem transfer_possible (o h : Status) :
    (∃ court permission, continues «rebbi-hiyya-b-uqba» o h court permission) ↔
      (o = priest ∧ h = priest) ∨ (o = levite ∧ h = levite) := by
  constructor
  · rintro ⟨_,_,_,h₁,h₂,_⟩
    grind
  · intro hyp
    refine ⟨True, False, rfl, ?_, ?_, Or.inl trivial⟩ <;> grind

theorem personal_status (court consent : Prop) :
    (continues «rebbi-hiyya-b-uqba» priest priest court consent ∨
     continues «rebbi-hiyya-b-uqba» levite levite court consent) ∧
    ¬ continues «rebbi-hiyya-b-uqba» poor poor court consent ↔ court ∨ consent := by
  simp [continues]

/-- Restrict collection to an oral loan proved by witnesses, absent
other objections. Land is the amount of eligible real property. -/
def position (authority : Person) (land : Nat) (collect : Prop) : Prop :=
  (authority = «rav» ∧ ¬ collect) ∨
  (authority = «rabbi-yochanan-b-napacha» ∧ (collect ↔ land > 0))

def oral (authority : Person) (land : Nat) := position authority land True

def transmitted (reporter authority : Person) (land : Nat) :=
  reporter = «rabbi-abahu» ∧ oral authority land

theorem oral_contrast (land : Nat) :
    (transmitted «rabbi-abahu» «rabbi-yochanan-b-napacha» land ∧
     ¬ oral «rav» land) ↔ 0 < land := by
  simp [transmitted, oral, position, «rav», «rabbi-yochanan-b-napacha»]

theorem collection_without_permission (o h : Status) (land : Nat) :
    (transmitted «rabbi-abahu» «rabbi-yochanan-b-napacha» land ∧
     ¬ continues «rebbi-hiyya-b-uqba» o h False False) ↔ land > 0 := by
  simp [transmitted, oral, position, continues]

theorem independent_tests (o h : Status) :
    (∀ permit collect : Prop, ∃ (consent : Prop) (land : Nat),
       (continues «rebbi-hiyya-b-uqba» o h False consent ↔ permit) ∧
       (transmitted «rabbi-abahu» «rabbi-yochanan-b-napacha» land ↔ collect)) ↔
      (o = priest ∨ o = levite) ∧ h = o := by
  classical
  constructor
  · intro all
    obtain ⟨_,_,hp,_⟩ := all True False
    exact ⟨(hp.mpr trivial).2.1, (hp.mpr trivial).2.2.1⟩
  · rintro ⟨status, matchesHeir⟩ permit collect
    refine ⟨permit, if collect then 1 else 0, ?_, ?_⟩
    · simp [continues, status, matchesHeir]
    · by_cases hc : collect <;> simp [transmitted, oral, position, hc]

end Talmud.TitheLoans
