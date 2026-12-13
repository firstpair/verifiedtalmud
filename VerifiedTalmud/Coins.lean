import VerifiedTalmud.Catalog

/-!
# Coins, reports and judicial oaths

SOURCE: Kiddushin 12a:5–11 and Jerusalem Kiddushin 1:1:23–25.
The Babylonian exchange distinguishes the value of the issar from
the silver basis of the peruta. All amounts below use exact whole
units. The Jerusalem report need not share the same valuations or
attributions. Do not silently harmonize Rabbi Simai's reports.

MODELING: Use four dinars to the sela and six ma'a to the dinar.
The longer chain of the anonymous baraita has two pundeyon per ma'a,
two issar per pundeyon and three further doublings. The alternative
has three hadreis per ma'a and three doublings.
-/
namespace Talmud.Coins
open Catalog

def standard : Nat := 2 * 2 * 2 * 2 * 2
def alternative : Nat := 3 * 2 * 2 * 2
def dinar : Nat := 6 * standard
def twoSela : Nat := 2 * 4 * dinar

/-- The numerical objection raised by Rav Yosef to Abaye, 12a:7.
The earlier wording and the elder's alternative are distinct. -/
def challenges (speaker listener : Person) (n : Nat) : Prop :=
  speaker = «rav-yosef-b-chiyya» ∧ listener = abaye ∧ n ≤ 2000

theorem two_sela_count :
    twoSela = 1536 ∧ challenges «rav-yosef-b-chiyya» abaye twoSela ∧
    1500 < twoSela ∧ 2000 - twoSela < twoSela - 1000 := by
  unfold challenges twoSela dinar standard
  decide

/-- The relative price of bronze varies. Link each rate to the speaker
who transmitted it, not to every sage named in the transmission. -/
def quote (transmitter : Person) (perIssar : Nat) : Prop :=
  (transmitter = «rav-dimi» ∧ perIssar = 8) ∨
  (transmitter = ravin ∧ perIssar = 6)

def consistent (transmitter : Person) (issars : Nat) : Prop :=
  ∃ rate, quote transmitter rate ∧ issars * rate = dinar

theorem exchange_rates (x y : Nat) :
    (consistent «rav-dimi» x ∧ consistent ravin y) ↔ x = 24 ∧ y = 32 := by
  simp [consistent, quote, «rav-dimi», ravin, dinar, standard]
  omega

theorem one_rate_impossible (i : Nat) :
    ¬ (consistent «rav-dimi» i ∧ consistent ravin i) := by
  rw [exchange_rates]
  omega

/-- Even without fixing the silver total, the two rates imply a
unique reduced ratio for positive integral inventories. -/
theorem common_silver (x y : Nat) (hx : 0 < x) :
    (∃ a b, quote «rav-dimi» a ∧ quote ravin b ∧ x*a = y*b) ↔
    ∃ k : Nat, 0 < k ∧ x = 3*k ∧ y = 4*k := by
  simp [quote, «rav-dimi», ravin]
  constructor
  · intro h
    exact ⟨x / 3, by omega⟩
  · rintro ⟨k,hk,h1,h2⟩
    omega

/-- DISPUTE: Abaye's suggested alignment of the reports with the
two baraitot (12a:8–10), before Rav Dimi replies. Compare with
Zeira's Jerusalem report of 24 per ma'a (1:1:24). -/
def proposed (speaker : Person) (perMaa : Nat) : Prop :=
  speaker = abaye ∧ perMaa = alternative

def jerusalemReport (speaker : Person) (perMaa : Nat) : Prop :=
  speaker = «rav-zera» ∧ perMaa = 24

theorem six_two_bases (m : Nat) (hz : jerusalemReport «rav-zera» m) :
    proposed abaye m ∧ 24 * 6 = 6 * m ∧ 32 * 6 = dinar ∧ 6 * m < dinar := by
  obtain ⟨_,rfl⟩ := hz
  unfold proposed alternative dinar standard
  decide

/-- Comparing a stable eight-per-issar report at 24 issar to a dinar
with the Jerusalem denomination attributed to Simai's period.
The first exchange rate is the Bavli's explanation, not a universal
price or a correction of the Jerusalem witness. -/
def simaiBavli (transmitter sage : Person) (rate : Nat) : Prop :=
  transmitter = «rav-dimi» ∧ sage = «rebbi-simai» ∧ quote transmitter rate

theorem different_standards (r m : Nat)
    (h : simaiBavli «rav-dimi» «rebbi-simai» r) (z : jerusalemReport «rav-zera» m) :
    24*r = 6*m + 48 ∧ 24*r = dinar := by
  simp [simaiBavli, quote, «rav-dimi», ravin] at h
  obtain ⟨_,rfl⟩ := z
  subst r
  decide

/-! ## Acknowledged and disputed amounts, Shevuot 38b:8–9, 39b:8–18

SOURCE: Rav takes the two ma'a as the denial, Shmuel as the whole
claim. Hold all other conditions fixed. Prices are in perutot and
the positive parameter s is the number of perutot per ma'a.
The disputed and admitted amounts must both be positive for partial
admission. The separate same-kind test matters at 39b:15–16.
-/

def amount (speaker : Person) (s admitted denied : Nat) : Prop :=
  0 < s ∧ 0 < admitted ∧ 0 < denied ∧
    ((speaker = rav ∧ 2*s ≤ denied) ∨
     (speaker = «shmuel-(amora)» ∧ 2*s ≤ admitted + denied))

private theorem byDenial (s a d : Nat) :
    amount rav s a d ↔ 0 < s ∧ 0 < a ∧ 2*s ≤ d := by
  simp [amount, rav, «shmuel-(amora)»]
  omega

private theorem byClaim (s a d : Nat) :
    amount «shmuel-(amora)» s a d ↔ 0 < s ∧ 0 < a ∧ 0 < d ∧ 2*s ≤ a+d := by
  simp [amount, rav, «shmuel-(amora)»]

theorem rav_implies_shmuel (s a d : Nat) (h : amount rav s a d) :
    amount «shmuel-(amora)» s a d := by
  rw [byDenial] at h
  rw [byClaim]
  omega

theorem disputed_band (s a d : Nat) (hs : 0 < s) (ha : 0 < a) :
    (amount «shmuel-(amora)» s a d ∧ ¬ amount rav s a d) ↔
    max 1 (2*s-a) ≤ d ∧ d < 2*s := by
  rw [byClaim, byDenial]
  omega

theorem exactly_one (s d : Nat) (hs : 0 < s) :
    (amount «shmuel-(amora)» s 1 d ∧ ¬ amount rav s 1 d) ↔ d+1 = 2*s := by
  rw [disputed_band s 1 d hs (by decide)]
  omega

theorem two_standards (d : Nat) :
    ((amount «shmuel-(amora)» standard 1 d ∧ ¬ amount rav standard 1 d) ↔ d = 63) ∧
    ((amount «shmuel-(amora)» alternative 1 d ∧ ¬ amount rav alternative 1 d) ↔ d = 47) := by
  rw [exactly_one standard d (by decide), exactly_one alternative d (by decide)]
  unfold standard alternative
  omega

def liable (speaker : Person) (s a d : Nat) (sameKind : Prop) :=
  sameKind ∧ amount speaker s a d

theorem literal_silver (s : Nat) (hs : 0 < s) :
    ¬ liable rav s 1 (2*s-1) True ∧
    ¬ liable «shmuel-(amora)» s 1 (2*s-1) False ∧
    liable «shmuel-(amora)» s 1 (2*s-1) True := by
  simp [liable, byDenial, byClaim]
  omega

/-- Jerusalem Shevuot 6:1:6 gives a necessary condition. Compare
only the amount test, without attributing a full converse to Zeira. -/
def amountFloor (speaker : Person) (s a d : Nat) : Prop :=
  speaker = «rav-zera» ∧ 1 ≤ a ∧ 2*s ≤ d

theorem zeira_floor (s a d : Nat) (hs : 0 < s) :
    amountFloor «rav-zera» s a d ↔ amount rav s a d := by
  rw [byDenial]
  simp [amountFloor]
  omega

/-- Jerusalem 6:1:4. A different basis for the oath. Assume ordinary
money for which two witnesses would require payment. Exclude fines
and land and keep this separate from an admission by the defendant.
-/
def oneWitness (speaker : Person) (s claim : Nat) : Prop :=
  (speaker = «shmuel-(amora)» ∧ 1 ≤ claim) ∨
  (speaker = «rav-chisda» ∧ 2*s ≤ claim)

theorem witness_gap (s c : Nat) :
    (oneWitness «shmuel-(amora)» s c ∧ ¬ oneWitness «rav-chisda» s c) ↔
      1 ≤ c ∧ c < 2*s := by
  simp [oneWitness, «shmuel-(amora)», «rav-chisda»]

theorem changed_basis (s c : Nat) (hs : 0 < s) :
    (oneWitness «shmuel-(amora)» s c ∧
      ¬ ∃ a d, c = a+d ∧ amount «shmuel-(amora)» s a d) ↔
      1 ≤ c ∧ c < 2*s := by
  simp only [oneWitness, byClaim, show «shmuel-(amora)» ≠ «rav-chisda» by decide,
    false_and, or_false, true_and]
  constructor
  · rintro ⟨hc,h⟩
    by_cases small : c < 2*s
    · exact ⟨hc,small⟩
    · exact False.elim (h ⟨1, c-1, by omega⟩)
  · rintro ⟨hc,hl⟩
    exact ⟨hc, by rintro ⟨a,d,h⟩; omega⟩

end Talmud.Coins
