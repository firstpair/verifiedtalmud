import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Ketubot 5:5:1–2 and 5:11:1. Rabbi Yohanan
HaSandlar (Guggenheimer's "the Alexandrian") is the tanna,
distinct from Rabbi Yohanan interpreting the dispute.
DISPUTE: Reish Lakish locates the dispute in excess output when
food is provided but the separate silver allowance is withheld.
Rabbi Yohanan places it after death without food support, and
reports agreement on dedication when food is supplied.
TEXT: Cached Venice has מח' סלעים and omits a negative in the
repeated allowance clause. Guggenheimer reads five and supplies
the negative, as at 5:11:1. We test the literal eight separately.
MODELING: Count only the amount of an identified surplus affected
by dedication. Zero need not indicate agreement about its status.
Do not presume the accounting threshold in one interpretation
determines what survives after death in the other.
-/

namespace Talmud.EarningsSurplus
open Catalog

def amount (sage : Person) (excess dedicated : Nat) :=
  (sage = «rabbi-meir» ∧ dedicated = excess) ∨
  (sage = «rabbi-yohanan-hasandlar» ∧ dedicated = 0)

def contested (interpreter : Person) (fed allowance afterDeath : Prop) :=
  (interpreter = «rabbi-shimon-b-lakish» ∧ fed ∧ ¬ allowance) ∨
  (interpreter = «rabbi-yochanan-b-napacha» ∧ ¬ fed ∧ afterDeath)

def consensus (interpreter : Person) (fed : Prop) :=
  interpreter = «rabbi-yochanan-b-napacha» ∧ fed

theorem disjoint_settings (f a d : Prop) :
    ¬ (contested «rabbi-shimon-b-lakish» f a d ∧
       contested «rabbi-yochanan-b-napacha» f a d) := by
  simp [contested, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]
  grind

theorem competing_diagnoses (f a d : Prop) :
    (contested «rabbi-shimon-b-lakish» f a d ∧
     consensus «rabbi-yochanan-b-napacha» f) ↔ f ∧ ¬ a := by
  simp [contested, consensus, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]
  grind

theorem unclassified (f a d : Prop) :
    (¬ contested «rabbi-shimon-b-lakish» f a d ∧
     ¬ contested «rabbi-yochanan-b-napacha» f a d ∧
     ¬ consensus «rabbi-yochanan-b-napacha» f) ↔ ¬ f ∧ ¬ d := by
  simp [contested, consensus, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]
  grind

/-- Quantify only Reish Lakish's proposed case in units of work by weight. -/
def result (interpreter sage : Person) (quota work dedicated : Nat) :=
  interpreter = «rabbi-shimon-b-lakish» ∧ amount sage (work - quota) dedicated

theorem difference (q w x y : Nat)
    (m : result «rabbi-shimon-b-lakish» «rabbi-meir» q w x)
    (s : result «rabbi-shimon-b-lakish» «rabbi-yohanan-hasandlar» q w y) :
    (x ≠ y ↔ q < w) ∧ x = y + (w-q) := by
  simp [result, amount, «rabbi-meir», «rabbi-yohanan-hasandlar»] at m s
  omega

theorem recover_quota (q w n : Nat) (hn : n > 0)
    (m : result «rabbi-shimon-b-lakish» «rabbi-meir» q w n) :
    ∀ q', result «rabbi-shimon-b-lakish» «rabbi-meir» q' w n ↔ q' = q := by
  intro q'
  simp [result, amount, «rabbi-meir», «rabbi-yohanan-hasandlar»] at m ⊢
  omega

theorem textual_gap (w five eight : Nat)
    (a : result «rabbi-shimon-b-lakish» «rabbi-meir» 5 w five)
    (b : result «rabbi-shimon-b-lakish» «rabbi-meir» 8 w eight) :
    five = eight + min 3 (w-5) ∧ (five = eight ↔ w ≤ 5) := by
  simp [result, amount, «rabbi-meir», «rabbi-yohanan-hasandlar»] at a b
  omega

theorem textual_effect (w : Nat) :
    (¬ result «rabbi-shimon-b-lakish» «rabbi-meir» 5 w 0 ∧
       result «rabbi-shimon-b-lakish» «rabbi-meir» 8 w 0) ↔
      5 < w ∧ w ≤ 8 := by
  simp [result, amount, «rabbi-meir», «rabbi-yohanan-hasandlar»]
  omega

theorem threshold_independent (q q' w n : Nat) :
    result «rabbi-shimon-b-lakish» «rabbi-yohanan-hasandlar» q w n ↔
    result «rabbi-shimon-b-lakish» «rabbi-yohanan-hasandlar» q' w n := by
  simp [result, amount, «rabbi-meir», «rabbi-yohanan-hasandlar»]

theorem regional_units (t : Person) (q w n : Nat) :
    result «rabbi-shimon-b-lakish» t (2*q) (2*w) (2*n) ↔
    result «rabbi-shimon-b-lakish» t q w n := by
  simp [result, amount]
  grind

theorem warp_not_woof (w : Nat) :
    (¬ result «rabbi-shimon-b-lakish» «rabbi-meir» 5 w 0 ∧
       result «rabbi-shimon-b-lakish» «rabbi-meir» 10 w 0) ↔
      5 < w ∧ w ≤ 10 := by
  simp [result, amount, «rabbi-meir», «rabbi-yohanan-hasandlar»]
  omega

end Talmud.EarningsSurplus
