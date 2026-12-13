import VerifiedTalmud.Catalog

/-!
# Canceling a delivery and explaining the ordinance

SOURCE: Gittin 32a:3–4, 9 and Venice Jerusalem Talmud Gittin 4:1:1,
4:2:1. Notice may reach the wife or the delivering agent, personally
or through a messenger. The earlier remote court procedure is the target
of Rabban Gamliel the Elder's ordinance. In Jerusalem 4:1:2, counting a
messenger toward two witnesses is a separate question from court size.

DISPUTE: Gittin 32b:10–11, 33a:5–8 and Jerusalem 4:2:3–4. Keep the
minimum court size, the effect of violating the ordinance, and the harms
cited for the ordinance independent. Schwab supplies three court members
parenthetically at 4:2:1. The Hebrew does not specify that number there.

MODELING: One otherwise valid dispatch and one unambiguous cancellation
attempt. Time indexes ordered events. Delivery has taken effect at its
index. An attempt starts to count only on communication. Ordinary witness
requirements are assumed satisfied except in the witness comparison below.
A court size is a minimum, and each size test may be paired hypothetically
with either view of the consequences. This does not attribute those pairs
to the speakers. We model cancellation of the pending delivery only, not
reuse of the document, later marital status, or a practical ruling.
-/

namespace Talmud.Gittin

inductive Route
  | agent | wife | court (members : Nat)
  deriving DecidableEq

def quorum (p : Person) (n : Nat) : Prop :=
  (p = Catalog.«rav-nachman-b-yaakov» ∧ 2 ≤ n) ∨
  (p = Catalog.«rav-sheshet» ∧ 3 ≤ n)

def barred (legislator : Person) (r : Route) : Prop :=
  legislator = Catalog.«rabban-gamliel-hazaken-(i)» ∧ ∃ n, r = .court n

/-- After the ordinance. Only the remote procedure invokes the two disputes. -/
def cancels (effect size : Person) (r : Route) (notice delivery : Nat) : Prop :=
  notice < delivery ∧
    match r with
    | .agent | .wife => True
    | .court n => effect = Catalog.«rabi» ∧ quorum size n

theorem missed_delivery (effect size : Person) (r : Route)
    (start delay delivery : Nat) (late : delivery ≤ start + delay) :
    ¬ cancels effect size r (start + delay) delivery := by
  intro h
  exact Nat.not_lt.mpr late h.1

theorem direct_notice (effect size : Person) (r : Route) (notice delivery : Nat)
    (allowed : ¬ barred Catalog.«rabban-gamliel-hazaken-(i)» r) :
    cancels effect size r notice delivery ↔ notice < delivery := by
  cases r <;> simp [barred, cancels] at *

theorem court_gap (n : Nat) :
    (quorum Catalog.«rav-nachman-b-yaakov» n ∧ ¬ quorum Catalog.«rav-sheshet» n) ↔
      n = 2 := by
  simp [quorum, Catalog.«rav-nachman-b-yaakov», Catalog.«rav-sheshet»]
  omega

theorem effect_gap (size : Person) (r : Route) (notice delivery : Nat) :
    (cancels Catalog.«rabi» size r notice delivery ∧
      ¬ cancels Catalog.«rabban-shimon-b-gamliel-(ii)» size r notice delivery) ↔
    notice < delivery ∧ ∃ n, r = .court n ∧ quorum size n := by
  cases r <;> simp [cancels, Catalog.«rabi», Catalog.«rabban-shimon-b-gamliel-(ii)»]

theorem ordinance_and_effect (r : Route) (size : Person) (notice delivery : Nat) :
    (barred Catalog.«rabban-gamliel-hazaken-(i)» r ∧
      cancels Catalog.«rabi» size r notice delivery) ↔
    (cancels Catalog.«rabi» size r notice delivery ∧
      ¬ cancels Catalog.«rabban-shimon-b-gamliel-(ii)» size r notice delivery) := by
  rw [effect_gap]
  cases r <;> simp [barred, cancels]

theorem two_member_case (notice delivery : Nat) (early : notice < delivery) :
    cancels Catalog.«rabi» Catalog.«rav-nachman-b-yaakov» (.court 2) notice delivery ∧
    ¬ cancels Catalog.«rabi» Catalog.«rav-sheshet» (.court 2) notice delivery ∧
    ¬ cancels Catalog.«rabban-shimon-b-gamliel-(ii)» Catalog.«rav-nachman-b-yaakov»
      (.court 2) notice delivery := by
  simp [cancels, quorum, early, Catalog.«rav-nachman-b-yaakov», Catalog.«rav-sheshet»,
    Catalog.«rabi», Catalog.«rabban-shimon-b-gamliel-(ii)»]

/-- In the Yerushalmi compare the two messengers with n other witnesses. -/
def witnesses (revocation : Bool) (n : Nat) : Prop :=
  2 ≤ n + (if revocation then 1 else 0)

theorem witness_gap (n : Nat) :
    (witnesses true n ∧ ¬ witnesses false n) ↔ n = 1 := by
  simp [witnesses]
  omega

inductive Concern
  | lineage | stranded
  deriving DecidableEq

/-- Only the explanations expressly linked to the ordinance in each passage. -/
def bavli (p : Person) (c : Concern) : Prop :=
  (p = Catalog.«rabbi-yochanan-b-napacha» ∧ c = .lineage) ∨
  (p = Catalog.«rabbi-shimon-b-lakish» ∧ c = .stranded)

def jerusalem (p : Person) (c : Concern) : Prop :=
  p = Catalog.«rabbi-shimon-b-lakish» ∧ (c = .lineage ∨ c = .stranded)

/-- Gittin 33a:6–7 associates each concern with a different minimum.
The publicity test is the passage's contrast of two with three people.
It says nothing about the chances of a message reaching a person today. -/
def Concern.sizeView : Concern → Person
  | .lineage => Catalog.«rav-nachman-b-yaakov»
  | .stranded => Catalog.«rav-sheshet»

theorem quiet_court (p : Person) (c : Concern) (n : Nat) :
    (bavli p c ∧ quorum c.sizeView n ∧ n < 3) ↔
      p = Catalog.«rabbi-yochanan-b-napacha» ∧ c = .lineage ∧ n = 2 := by
  cases c <;> simp [bavli, Concern.sizeView, quorum,
    Catalog.«rav-nachman-b-yaakov», Catalog.«rav-sheshet»] <;> grind

theorem additional_report (c : Concern) :
    (jerusalem Catalog.«rabbi-shimon-b-lakish» c ∧
      ¬ bavli Catalog.«rabbi-shimon-b-lakish» c) ↔ c = .lineage := by
  cases c <;> simp [jerusalem, bavli, Catalog.«rabbi-yochanan-b-napacha»,
    Catalog.«rabbi-shimon-b-lakish»]

theorem shared_attribution (p : Person) (c : Concern) :
    (bavli p c ∧ jerusalem p c) ↔ p = Catalog.«rabbi-shimon-b-lakish» ∧ c = .stranded := by
  have h : Catalog.«rabbi-yochanan-b-napacha» ≠ Catalog.«rabbi-shimon-b-lakish» := by decide
  cases c <;> simp [bavli, jerusalem] <;> grind

/-- The two simplest error scenarios in Jerusalem 4:2:3. The lineage risk
also has a longer route via an intervening betrothal, modeled separately. -/
def initialRisk (p : Person) (c : Concern) (actual believed : Bool) : Prop :=
  jerusalem p c ∧
    match c with
    | .lineage => actual = true ∧ believed = false
    | .stranded => actual = false ∧ believed = true

theorem mistaken_belief (actual believed : Bool) :
    (∃ c, initialRisk Catalog.«rabbi-shimon-b-lakish» c actual believed) ↔
      actual ≠ believed := by
  constructor
  · rintro ⟨c, _, h⟩
    cases c <;> simp at h <;> grind
  · intro h
    cases actual <;> cases believed <;> try contradiction
    · exact ⟨.stranded, by simp [initialRisk, jerusalem]⟩
    · exact ⟨.lineage, by simp [initialRisk, jerusalem]⟩

/-- The last flag stands for the complete further sequence in the text:
an effective betrothal mistaken for a nullity, followed by a later union
after the first husband's death. It is not merely a second proposal. -/
def lineageRisk (p : Person) (actual believed further : Bool) : Prop :=
  initialRisk p .lineage actual believed ∨
    (initialRisk p .stranded actual believed ∧ further = true)

theorem overlapping_risks (actual believed further : Bool) :
    (initialRisk Catalog.«rabbi-shimon-b-lakish» .stranded actual believed ∧
      lineageRisk Catalog.«rabbi-shimon-b-lakish» actual believed further) ↔
      actual = false ∧ believed = true ∧ further = true := by
  cases actual <;> cases believed <;> cases further <;>
    simp [lineageRisk, initialRisk, jerusalem]

end Talmud.Gittin
