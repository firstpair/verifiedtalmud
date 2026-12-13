import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 5a:8–20 and 5b:1–2.
MODEL: Distinguish eligible Levites from the census and distinguish
ordinary from sanctuary weights. Use shekels unless explicitly converting.
Rav Ahai's objection tests a possible reserve, not a historical claim.
-/

namespace Talmud.SanctuaryWeights
open Catalog

def eligible (interpreter : Person) (total first available : Nat) : Prop :=
  interpreter = «abaye» ∧ first ≤ total ∧ available = total-first

theorem missingLevites (first : Nat) :
    eligible «abaye» 22300 first 22000 ↔ first = 300 := by
  simp only [eligible, true_and]
  omega

theorem ownOnly (n f a added : Nat) (h : eligible «abaye» n f a) :
    eligible «abaye» (n+added) (f+added) a ∧ n = a+f := by
  simp only [eligible, true_and] at h ⊢
  omega

/-- 603,550 half-shekels, 100 talents of sixty maneh, 1,775 shekels
    separately itemized. Any unreported balance is 'reserve'. -/
def balance (treasurer : Person) (maneh reserve : Nat) : Prop :=
  treasurer = «moses» ∧ 603550 = 2*(100*60*maneh + 1775 + reserve)

def objection (speaker : Person) (reserve : Nat) : Prop :=
  speaker = «rav-achai» ∧ balance «moses» 25 reserve

theorem possibleReserve (n : Nat) :
    objection «rav-achai» n ↔ n = 100*60*25 := by
  simp only [objection, balance, true_and]
  omega

theorem forcedUnit (m : Nat) :
    balance «moses» m 0 ↔ m = 2*25 := by
  simp only [balance, true_and]
  omega

def doubled (teacher : Person) (unit : Nat) : Prop :=
  teacher = «rabban-yochanan-b-zakkai» ∧ unit = 2*25

theorem pennyAccount (unit extra : Nat)
    (h : doubled «rabban-yochanan-b-zakkai» unit) (k : balance «moses» unit extra) :
    extra = 0 ∧ 60*unit > 1775 ∧ 60*25 ≤ 1775 := by
  unfold doubled at h
  unfold balance at k
  omega

theorem notationInsufficient :
    60*25 ≤ 1775 ∧ 1775 < 100*(60*25) ∧
    60*25 ≤ 2400 ∧ 2400 < 10*(60*25) := by
  decide

def verse (speaker prophet : Person) (u : Nat) : Prop :=
  speaker = «rav-chisda» ∧ prophet = «ezekiel» ∧ u = 20+25+10+5

theorem finalSixth (new old : Nat)
    (hv : verse «rav-chisda» «ezekiel» new)
    (hd : doubled «rabban-yochanan-b-zakkai» old) :
    6*(new-old) = new ∧ 5*(new-old) = old ∧ 4*new = 240 := by
  unfold verse at hv
  unfold doubled at hd
  omega

theorem maximumIncrease (base rise : Nat) :
    6*rise ≤ base+rise ↔ rise ≤ base/5 := by
  omega

theorem minimumOld (new old : Nat) (h : verse «rav-chisda» «ezekiel» new)
    (hd : old ≤ new) :
    6*(new-old) ≤ new ↔ 50 ≤ old := by
  unfold verse at h
  omega

end Talmud.SanctuaryWeights
