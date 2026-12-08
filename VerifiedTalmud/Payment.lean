import VerifiedTalmud.Damages

/-!
# What is actually paid (Bava Kamma 1:4, 3:9)

`Damages.lean` says what *fraction* of the damage is owed.  This file turns the
fraction into an amount, adds the rule that a tam pays only "from its body",
and checks the worked examples of Mishnah BK 3:9.

MODELING: amounts are natural numbers in the smallest coin, and half of an odd
amount rounds down.  Every worked example below uses even numbers.
-/

namespace Talmud.BavaKamma

/-- Apply a liability fraction to an assessed damage. -/
def Fraction.of : Fraction → Nat → Nat
  | .exempt, _ => 0
  | .half,   d => d / 2
  | .full,   d => d

/-- The amount owed.

SOURCE: Mishnah BK 1:4: "What is the difference between tam and muad?  The tam
pays half damage from its body (migufo), and the muad pays full damage from the
best property (min ha'aliyah)."  So the claim against a tam can never exceed
what the goring animal itself is worth.

`oxValue` is the value of the damaging animal; it matters only for a tam.

MODELING: pebbles pay half damage but from the best property, not from the
body.  Rava leaves this open at BK 18a; we follow the codified ruling
(Rambam, Nizkei Mamon 2:3, cited from memory).

MODELING: when Rabbi Tarfon makes a tam pay full damage in the victim's domain
we still cap the payment at the animal's value.  The sources we worked from do
not settle this and it should be checked. -/
def payment (o : Opinions) (c : Case) (damage oxValue : Nat) : Nat :=
  let owed := (liability o c).of damage
  match c.agent with
  | .keren .tam => min owed oxValue
  | _           => owed

/-! ## General facts -/

/-- Nobody ever pays more than the damage done.  (Bava Kamma's damages are
compensation; the fines of double, fourfold and fivefold payment belong to
theft, chapter 7.) -/
theorem payment_le_damage (o : Opinions) (c : Case) (damage oxValue : Nat) :
    payment o c damage oxValue ≤ damage := by
  have h : (liability o c).of damage ≤ damage := by
    cases liability o c <;> simp [Fraction.of] <;> omega
  unfold payment
  split <;> simp only <;> omega

/-- A tam never costs its owner more than the animal is worth. -/
theorem tam_payment_le_ox (o : Opinions) (d : Domain) (v : Victim) (h : Harm)
    (damage oxValue : Nat) :
    payment o ⟨.keren .tam, d, v, h⟩ damage oxValue ≤ oxValue := by
  simp only [payment]; omega

/-- A muad's owner has no such protection: the payment does not depend on the
animal's value at all. -/
theorem muad_payment_ignores_ox (o : Opinions) (d : Domain) (v : Victim) (h : Harm)
    (damage x y : Nat) :
    payment o ⟨.keren .muad, d, v, h⟩ damage x = payment o ⟨.keren .muad, d, v, h⟩ damage y := by
  simp [payment]

/-- A concrete case where the cap bites: an ox worth 50 does 200 of damage in
the public domain.  As a tam its owner pays 50; as a muad, 200. -/
example : payment halakha ⟨.keren .tam,  .publicDomain, .animal, .death⟩ 200 50 = 50  := by decide
example : payment halakha ⟨.keren .muad, .publicDomain, .animal, .death⟩ 200 50 = 200 := by decide

/-- Two tam oxen that injure each other pay half of the *difference*
(Mishnah BK 3:8: "they pay half damage on the surplus").  Stated for the net
transfer when neither claim is capped by the animals' values. -/
theorem mutual_tam_net (d₁ d₂ : Nat) (hle : d₂ ≤ d₁) (hev₁ : d₁ % 2 = 0) (hev₂ : d₂ % 2 = 0) :
    Fraction.half.of d₁ - Fraction.half.of d₂ = Fraction.half.of (d₁ - d₂) := by
  simp only [Fraction.of]; omega

/-! ## Mishnah BK 3:9 -/

/-- "An ox worth a maneh (100) gored an ox worth 200, and the carcass is worth
nothing: he takes the ox."  Half the damage is 100, which is the whole value of
the goring ox. -/
theorem mishnah_3_9_takes_the_ox :
    payment halakha ⟨.keren .tam, .publicDomain, .animal, .death⟩ (200 - 0) 100 = 100 := by
  decide

/-- More generally: whenever half the damage reaches the goring tam's value,
the victim's owner takes the whole animal and nothing more. -/
theorem tam_takes_the_ox (damage oxValue : Nat) (hbig : oxValue ≤ damage / 2) :
    payment halakha ⟨.keren .tam, .publicDomain, .animal, .death⟩ damage oxValue = oxValue := by
  simp [payment, liability, halakha, Fraction.of]; omega

/-- Exodus 21:35 read literally: "they shall sell the live ox and divide its
price, and the dead one they shall also divide."  Each side ends up holding
this much. -/
def literalSplit (live carcass : Nat) : Nat := (live + carcass) / 2

/-- What the victim's owner holds under the half-damage rule: the carcass,
plus half of the loss in value. -/
def victimHolds (victimValue carcass : Nat) : Nat :=
  carcass + Fraction.half.of (victimValue - carcass)

/-- DISPUTE, Mishnah BK 3:9: which case does the verse describe?
Rabbi Meir: an ox worth 200 gores an ox worth 200 and the carcass is worth
nothing.  Rabbi Yehuda: the same, but the carcass is worth 50, so that "the
dead one they shall also divide" has something to divide.

Both agree on the law.  The theorem shows why the dispute is only about the
verse: whenever the two oxen were worth the same, the literal division of the
verse and the half-damage rule give the victim's owner the same holding,
whatever the carcass is worth. -/
theorem literal_split_eq_half_damage (value carcass : Nat) (hc : carcass ≤ value) :
    literalSplit value carcass = victimHolds value carcass := by
  simp only [literalSplit, victimHolds, Fraction.of]; omega

/-- Rabbi Yehuda's case: each side holds 125. -/
example : literalSplit 200 50 = 125 ∧ victimHolds 200 50 = 125 := by decide

/-- Rabbi Meir's case: each side holds 100. -/
example : literalSplit 200 0 = 100 ∧ victimHolds 200 0 = 100 := by decide

/-- Under the half-damage rule the victim's owner never comes out ahead of
where he started. -/
theorem victim_never_profits (value carcass : Nat) (hc : carcass ≤ value) :
    victimHolds value carcass ≤ value := by
  simp only [victimHolds, Fraction.of]; omega

/-- The literal division does not have that property once the oxen differ in
value, which is why the verse must be speaking of oxen of equal worth
(compare BK 34a and Rashi on Exodus 21:35).  Here an ox worth 500 kills an ox
worth 100 whose carcass is worth 20: literal division would hand the victim's
owner 260, the half-damage rule 60. -/
example : literalSplit 500 20 = 260 ∧ victimHolds 100 20 = 60 := by decide

end Talmud.BavaKamma
