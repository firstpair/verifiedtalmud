import VerifiedTalmud.Catalog

/-!
# Testing an inference from a report

SOURCE: Jerusalem Talmud Yevamot 16:5:1,3–4. Follow Guggenheimer's
Hebrew and English for Rabbi Yehuda ben Bava's clause about intent.
The Venice text lacks the clear conditional wording in its second half.
Rabbi Yohanan and Reish Lakish give different signs of intent.

MODELING: Test the intent screen alone, assuming other requirements.
Compare the two signs as proposed definitions, without claiming both
were adopted. The report about Abba Simai establishes absence aboard
his ship. No inference is made about his fate by other causes.

DISPUTE: Jerusalem Talmud Yevamot 16:7:2. Rabbi Jeremiah accepts a
written death report. Rabbi Abun bar Cahana rejects it. His supporting
baraita contrasts collecting a debt against encumbered property. We
keep the attribution separate from the baraita's loan rule. For the
exclusion list read Venice "a witness from a witness", as distinct
from the English translation's "single witness".

MODELING: Count only opportunities for the stated proofs. Each
available item is assumed otherwise valid and no contrary testimony
is present. This is not a general theory of admissibility.
-/

namespace Talmud.YevamotEvidence
open Catalog

def intended (p : Person) (mentioned asked : Prop) :=
  (p = «rabbi-yochanan-b-napacha» ∧ mentioned) ∨
  (p = «rabbi-shimon-b-lakish» ∧ asked)

def passes (teacher reader : Person) (israel mention answer : Prop) :=
  teacher = «rabbi-yehudah-b-bava» ∧ (israel ↔ intended reader mention answer)

theorem disagreement (j m q : Prop) :
    (¬ (passes «rabbi-yehudah-b-bava» «rabbi-yochanan-b-napacha» j m q ↔
        passes «rabbi-yehudah-b-bava» «rabbi-shimon-b-lakish» j m q)) ↔
      ¬ (m ↔ q) := by
  simp [passes,intended,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  grind

theorem both_pass (j m q : Prop) :
    (passes «rabbi-yehudah-b-bava» «rabbi-yochanan-b-napacha» j m q ∧
     passes «rabbi-yehudah-b-bava» «rabbi-shimon-b-lakish» j m q) ↔
    (j ∧ m ∧ q) ∨ (¬ j ∧ ¬ m ∧ ¬ q) := by
  simp [passes,intended,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  grind

theorem direction_reverses (m q : Prop) :
    (passes «rabbi-yehudah-b-bava» «rabbi-yochanan-b-napacha» True m q ∧
     ¬ passes «rabbi-yehudah-b-bava» «rabbi-shimon-b-lakish» True m q) ↔
    (passes «rabbi-yehudah-b-bava» «rabbi-shimon-b-lakish» False m q ∧
     ¬ passes «rabbi-yehudah-b-bava» «rabbi-yochanan-b-napacha» False m q) := by
  simp [passes, and_comm]

def voyage (reporter source owner : Person) (sank aboard : Prop) :=
  reporter = «rebbi-abba-b-zavida» ∧ source = rav ∧ owner = «abba-simai» ∧
    sank ∧ ¬ aboard

theorem owner_absent (sank aboard : Prop)
    (h : voyage «rebbi-abba-b-zavida» rav «abba-simai» sank aboard) :
    ¬ (sank → aboard) ∧ ¬ (sank ∧ aboard) := by
  obtain ⟨_,_,_,hs,ha⟩ := h
  exact ⟨fun f => ha (f hs), fun p => ha p.2⟩

theorem sinking_not_proof (s a : Prop)
    (h : voyage «rebbi-abba-b-zavida» rav «abba-simai» s a) :
    ¬ ∀ lost : Prop, (s ∧ a → lost) → (s → lost) := by
  intro general
  exact (owner_absent s a h).1 (general a (fun ha => ha.2))

/-- Test only the numerical screen of the older report and its
one-witness exception. Restrict to otherwise qualified direct witnesses. -/
def sufficient (reporter transmitter source : Person) (n : Nat) :=
  reporter = «rabbi-akiva» ∧ transmitter = «nehemiah-of-badala» ∧
    source = «rabban-gamliel-hazaken-(i)» ∧ 1 ≤ n

theorem exact_change (n : Nat) :
    (sufficient «rabbi-akiva» «nehemiah-of-badala» «rabban-gamliel-hazaken-(i)» n ∧
      ¬ 2 ≤ n) ↔ n = 1 := by
  simp [sufficient]
  omega

inductive Issue where
  | death | securedLoan
  deriving DecidableEq

/-- The opposing baraita permits oral evidence in the first case,
while only documentation extends collection to encumbered assets. -/
def baraita : Issue → Prop → Prop → Prop
  | .death, oral, _ => oral
  | .securedLoan, _, written => written

def accepts (teacher : Person) (oral written : Prop) :=
  oral ∨ (teacher = «rabbi-yirmeyah» ∧ written)

theorem writing_decisive (o w : Prop) :
    (accepts «rabbi-yirmeyah» o w ∧ ¬ baraita .death o w) ↔ w ∧ ¬ o := by
  simp [accepts,baraita]
  grind

theorem no_global_ranking :
    ¬ ∃ stronger : Prop, ∀ issue,
      (baraita issue True False ↔ stronger) := by
  rintro ⟨p,h⟩
  exact (h .securedLoan).mpr ((h .death).mp trivial)

theorem robust_evidence (o w : Prop) :
    (accepts «rabbi-yirmeyah» o w ∧ ∀ i, baraita i o w) ↔ o ∧ w := by
  constructor
  · exact fun h => ⟨h.2 .death, h.2 .securedLoan⟩
  · rintro ⟨x,y⟩
    exact ⟨Or.inl x,fun i => by cases i <;> assumption⟩

/-- The direction of the analogy needs a further premise. -/
theorem indirect_not_enough :
    ¬ ∀ indirect oral written : Prop,
      indirect → (accepts «rabbi-yirmeyah» oral written ↔ baraita .death oral written) := by
  intro h
  have v := h True False True trivial
  exact v.mp (Or.inr ⟨rfl,trivial⟩)

end Talmud.YevamotEvidence
