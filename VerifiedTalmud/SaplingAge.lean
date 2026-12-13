import VerifiedTalmud.Catalog

namespace Talmud.SaplingAge
open Catalog

/- SOURCE: Jerusalem Sheviit 1:6:1–3. Abba bar Jacob in the name of
Johanan resolves the alternative readings of Eleazar ben Azariah.
MODELING: t counts completed years. At an endpoint the status has
already changed. No calendar for redemption is imposed. The later age
series for vines, figs and olives is compared separately as reported
by Rabbi, rather than attributed verbatim to Joshua. -/

def naturalReading (reporter teacher tanna : Person) (t lapse : Nat) :=
  reporter = «rabbi-abba-b-yaakov» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  tanna = «rabbi-elazar-b-azaryah» ∧ t < lapse

def sevenYears (p : Person) (t : Nat) := p = «rabbi-yehoshua-b-hananyah» ∧ t < 7

theorem redemptionGap (t redeem lapse : Nat) (h : redeem ≤ lapse) :
    (¬ (naturalReading «rabbi-abba-b-yaakov» «rabbi-yochanan-b-napacha»
      «rabbi-elazar-b-azaryah» t lapse ↔ t < redeem)) ↔ redeem ≤ t ∧ t < lapse := by
  simp only [naturalReading, eq_self, true_and]
  omega

theorem identicalCutoffs (lapse : Nat) :
    (∀ t, naturalReading «rabbi-abba-b-yaakov» «rabbi-yochanan-b-napacha»
      «rabbi-elazar-b-azaryah» t lapse ↔ sevenYears «rabbi-yehoshua-b-hananyah» t) ↔
    lapse = 7 := by
  simp only [naturalReading, sevenYears, eq_self, true_and]
  constructor
  · intro h
    have h₆ := h 6
    have h₇ := h 7
    omega
  · rintro rfl t
    rfl

inductive Species where | vine | fig | olive

def years : Species → Nat
  | .vine => 5
  | .fig => 6
  | .olive => 7

def byKind (p : Person) (s : Species) (t : Nat) := p = rabi ∧ t < years s

theorem envelope (t : Nat) :
    (sevenYears «rabbi-yehoshua-b-hananyah» t ↔ ∃ s, byKind rabi s t) ∧
      ((∀ s, byKind rabi s t) ↔ t < 5) := by
  simp only [sevenYears, byKind, eq_self, true_and]
  exact ⟨⟨fun h => ⟨.olive, h⟩, by
    rintro ⟨s,h⟩
    cases s <;> simp [years] at h <;> omega⟩, ⟨fun h => h .vine, by
      intro h s
      cases s <;> simp [years] <;> omega⟩⟩

theorem partialAgreement (t : Nat) :
    (sevenYears «rabbi-yehoshua-b-hananyah» t ∧ ∃ s, ¬ byKind rabi s t) ↔
    t = 5 ∨ t = 6 := by
  rw [← Classical.not_forall, (envelope t).2]
  simp only [sevenYears, eq_self, true_and]
  omega

theorem ageFromTwoTrees (t : Nat) : byKind rabi .fig t ∧ ¬ byKind rabi .vine t ↔ t = 5 := by
  simp only [byKind, years, eq_self, true_and]
  omega

end Talmud.SaplingAge
