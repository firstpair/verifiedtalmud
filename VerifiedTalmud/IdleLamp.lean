import VerifiedTalmud.Catalog

namespace Talmud.IdleLamp
open Catalog

/- SOURCE: Jerusalem Beitzah 5:2:16. The objection to Hizqiah
points to an independent permission for food and invokes the
Sabbath/holiday contrast. Nahum, brother of Rabbi Ila, asks
Rabbi Yohanan and receives an instruction neither to forbid nor
to permit. Keep a public instruction distinct from a proposition
about the lamp. The two schools remain collective.

MODELING: isolate the anti-redundancy argument. In a two-case
universe an added permission must apply beyond the food case
if it is to add anything. Test the importance of that restriction. -/
inductive Use where | food | idle | further
  deriving DecidableEq
open Use

def adds (allowed domain : Use → Prop) :=
  ∃ use, domain use ∧ use ≠ food ∧ allowed use

theorem restricted_argument (allowed : Use → Prop) :
    adds allowed (fun u => u = food ∨ u = idle) ↔ allowed idle := by
  constructor
  · rintro ⟨u,h,n,a⟩
    rcases h with rfl | rfl
    · contradiction
    · exact a
  · exact fun h => ⟨idle,Or.inr rfl,by decide,h⟩

theorem extra_case :
    ∃ allowed, allowed food ∧ adds allowed (fun _ => True) ∧ ¬ allowed idle := by
  exact ⟨fun u => u ≠ idle,by decide,⟨further,trivial,by decide,by decide⟩,fun h => h rfl⟩

inductive Advice where | forbid | permit | withhold
  deriving DecidableEq
open Advice

def reply (asker teacher : Person) (a : Advice) :=
  asker = «rebbi-nahum-the-brother-of-rebbi-ila» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  a ≠ forbid ∧ a ≠ permit

def consistent (a : Advice) (permission : Prop) :=
  (a = permit → permission) ∧ (a = forbid → ¬ permission)

theorem no_forced_verdict (a : Advice) :
    reply «rebbi-nahum-the-brother-of-rebbi-ila» «rabbi-yochanan-b-napacha» a ↔
      consistent a True ∧ consistent a False := by
  cases a <;> simp [reply,consistent]

theorem reason_and_reply (a : Advice)
    (h : reply «rebbi-nahum-the-brother-of-rebbi-ila» «rabbi-yochanan-b-napacha» a)
    (rule : Use → Prop) :
    (adds rule (fun u => u = food ∨ u = idle) ∧ consistent a (rule idle)) ↔ rule idle := by
  rw [restricted_argument]
  simp [consistent,h.2.2.1,h.2.2.2]

theorem binary_loss (code : Advice → Bool)
    (yes : code permit = true) (no : code forbid = false) (a : Advice)
    (h : reply «rebbi-nahum-the-brother-of-rebbi-ila» «rabbi-yochanan-b-napacha» a) :
    ∃ other, other ≠ a ∧ code other = code a ∧
      ¬ reply «rebbi-nahum-the-brother-of-rebbi-ila» «rabbi-yochanan-b-napacha» other := by
  cases hc : code a
  · exact ⟨forbid,Ne.symm h.2.2.1,no,fun k => k.2.2.1 rfl⟩
  · exact ⟨permit,Ne.symm h.2.2.2,yes,fun k => k.2.2.2 rfl⟩

end Talmud.IdleLamp
