import VerifiedTalmud.Catalog

/-!
# When does an estate count as large?

SOURCE: Jerusalem Talmud Bava Batra 9:1:1,3–4,6 (Venice). Rav
requires provision for twelve months. Shmuel associates this with
Rabban Gamliel son of Rabbi and contrasts the Sages' variable horizon.
Rabbi Yohanan answers Nathan bar Hoshaia about later diminution.

MODELING: Measure available assets in whole months of support for
both groups at constant cost. Model one daughter and one support
endpoint, the earlier of adulthood or marriage. Other estate charges
have already been allowed for. Do not infer entitlement amounts.
For the two alternative readings of the year test in 9:1:4 follow
Guggenheimer without assigning either reading to a particular speaker.

DISPUTE: 9:1:6. Read Rav Hananel citing Rav (supplied in Venice),
and Rabbi Zeira citing Abba bar Jeremiah, as parallel reports
rejecting Admon's seven positions. Rabbi Abba bar Zavda reports Rabbi
Isaac bar Haqula following Admon where Rabban Gamliel endorses him.
Both Hebrew editions read Rabban Gamliel here and at 9:1:1, unlike
Guggenheimer's English "Rabban Simeon ben Gamliel". Distinguish this
unqualified name from the explicit patronymic in 9:1:3.

MODELING: Compare a blanket reading with a one-way implication. No
claim about how many of the seven actually received endorsement.
-/

namespace Talmud.EstateSupport
open Catalog

def fixed (teacher : Person) (stock : Nat) := teacher = rav ∧ 12 ≤ stock

def variableTerm (reporter : Person) (adult marriage stock : Nat) :=
  reporter = «shmuel-(amora)» ∧ min adult marriage ≤ stock

theorem early_endpoint (a m s : Nat) :
    (variableTerm «shmuel-(amora)» a m s ∧ ¬ fixed rav s) ↔
    (a ≤ s ∨ m ≤ s) ∧ s < 12 := by
  simp [variableTerm, fixed]
  omega

theorem late_endpoint (a m s : Nat) :
    (fixed rav s ∧ ¬ variableTerm «shmuel-(amora)» a m s) ↔
    12 ≤ s ∧ s < a ∧ s < m := by
  simp [variableTerm, fixed]
  omega

def attributed (reporter authority : Person) (s : Nat) :=
  reporter = «shmuel-(amora)» ∧ authority = «rabban-gamliel-b-rabbi-(iii)» ∧ 12 ≤ s

theorem identical_thresholds (a m : Nat) :
    (∀ s, attributed «shmuel-(amora)» «rabban-gamliel-b-rabbi-(iii)» s ↔
      variableTerm «shmuel-(amora)» a m s) ↔ min a m = 12 := by
  simp [attributed, variableTerm]
  constructor
  · intro h
    have h₁ := h 12
    have h₂ := h (min a m)
    omega
  · intro h s
    omega

theorem limiting_date (a m s : Nat) :
    (variableTerm «shmuel-(amora)» a m s ∧
      ¬ variableTerm «shmuel-(amora)» (a+1) m s) ↔ s = a ∧ s < m := by
  simp [variableTerm]
  omega

/-- The answer preserves an admission already made on the year test. -/
def continued (asker teacher : Person) (initial later : Nat) :=
  asker = «rebbi-nathan-b-hoshaiah» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  12 ≤ initial ∧ later ≤ initial

theorem later_shortfall (s loss : Nat) (real : loss ≤ s) :
    (continued «rebbi-nathan-b-hoshaiah» «rabbi-yochanan-b-napacha» s (s-loss) ∧
      ¬ fixed rav (s-loss)) ↔ 12 ≤ s ∧ s-12 < loss := by
  simp [continued, fixed]
  omega

theorem final_value_insufficient (s : Nat) :
    (∃ a b, b ≥ s ∧ continued «rebbi-nathan-b-hoshaiah» «rabbi-yochanan-b-napacha» a s ∧
       ¬ continued «rebbi-nathan-b-hoshaiah» «rabbi-yochanan-b-napacha» b s) ↔ s < 12 := by
  unfold continued
  constructor
  · rintro ⟨a,b,hb,_,hk⟩
    by_cases h : 12 ≤ b
    · exact False.elim (hk ⟨rfl,rfl,h,hb⟩)
    · omega
  · intro h
    exact ⟨12,s,Nat.le_refl _,⟨rfl,rfl,Nat.le_refl _,by omega⟩,fun k => by have := k.2.2.1; omega⟩

theorem reserve_readings (s : Nat) :
    (12 ≤ s ∧ ¬ 12 ≤ s-12) ↔ 12 ≤ s ∧ s < 24 := by
  omega

def blanket (transmitter source subject : Person) (follow : Fin 7 → Prop) :=
  ((transmitter = «rav-chananel» ∧ source = rav) ∨
    (transmitter = «rav-zera» ∧ source = «rebbi-abba-b-jeremiah»)) ∧
  subject = admon ∧ ∀ i, ¬ follow i

def exceptionRule (transmitter source endorser subject : Person)
    (endorsed follow : Fin 7 → Prop) :=
  transmitter = «rebbi-abba-b-zavida» ∧ source = «rebbi-isaac-b-haqula» ∧
  endorser = «rabban-gamliel» ∧ subject = admon ∧ ∀ i, endorsed i → follow i

theorem parallel_reports (f : Fin 7 → Prop) :
    blanket «rav-chananel» rav admon f ↔
    blanket «rav-zera» «rebbi-abba-b-jeremiah» admon f := by
  simp [blanket]

theorem compatible_reports (e : Fin 7 → Prop) :
    (∃ f, blanket «rav-zera» «rebbi-abba-b-jeremiah» admon f ∧
      exceptionRule «rebbi-abba-b-zavida» «rebbi-isaac-b-haqula» «rabban-gamliel» admon e f)
      ↔ ∀ i, ¬ e i := by
  constructor
  · rintro ⟨f, h, k⟩ i hi
    exact h.2.2 i (k.2.2.2.2 i hi)
  · intro h
    exact ⟨e, ⟨.inr ⟨rfl,rfl⟩,rfl,h⟩, rfl,rfl,rfl,rfl, fun _ x => x⟩

theorem endorsement_limits (e : Fin 7 → Prop) (i : Fin 7) :
    (∀ f, exceptionRule «rebbi-abba-b-zavida» «rebbi-isaac-b-haqula» «rabban-gamliel» admon e f →
      f i) ↔ e i := by
  constructor
  · intro h
    exact h e ⟨rfl,rfl,rfl,rfl, fun _ x => x⟩
  · intro h f hf
    exact hf.2.2.2.2 i h

theorem endorsed_case (e : Fin 7 → Prop) (i : Fin 7) (approval : e i) :
    ¬ ∃ f, blanket «rav-chananel» rav admon f ∧
      exceptionRule «rebbi-abba-b-zavida» «rebbi-isaac-b-haqula» «rabban-gamliel» admon e f := by
  rintro ⟨f, h, k⟩
  exact (compatible_reports e).mp ⟨f,(parallel_reports f).mp h,k⟩ i approval

end Talmud.EstateSupport
