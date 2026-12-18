import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 24a:12–17, 24b:2–10 and 25a:1–7.
MODEL: One beit kor. Base amounts in pundeyon, excluding the owner's
additional fifth. Compare cycle conventions by their potential year
counts, distinct from actual redemption in any particular year.
-/

namespace Talmud.JubileeField
open Catalog

def yearCount (reader : Person) (overlap : Bool) (years : Nat) : Prop :=
  let span := if overlap then 49 else 50
  (reader = «rav» ∧ years = span) ∨
  (reader = «shmuel-(amora)» ∧ years + 1 = span)

def attribution14 : List String := ["רב", "ושמואל", "דאמרי", "תרוייהו", "אין", "מקדישין", "ליגאל", "בגירוע", "פחות", "משתי", "שנים", "וכיון", "דאין", "מקדישין", "ליגאל", "בגירוע", "פחות", "משתי", "שנים", "יהא", "אדם", "חס", "על", "נכסיו", "ואל", "יקדיש", "פחות", "משתי", "שנים"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution14.drop 0).take 3 = ["רב", "ושמואל", "דאמרי"]) else
  if p = «shmuel-(amora)» then decide ((attribution14.drop 1).take 2 = ["ושמואל", "דאמרי"]) else
  false

theorem oneYear (b : Bool) (r s : Nat)
    (hr : yearCount «rav» b r) (hs : yearCount «shmuel-(amora)» b s) :
    r = s+1 := by
  cases b <;> simp [yearCount, «rav», «shmuel-(amora)»] at hr hs <;> omega

theorem equalCounts (a b : Bool) (r s : Nat)
    (hr : yearCount «rav» a r) (hs : yearCount «shmuel-(amora)» b s) :
    r = s ↔ a = true ∧ b = false := by
  cases a <;> cases b <;> simp [yearCount, «rav», «shmuel-(amora)»] at hr hs ⊢ <;> omega

def quotedRate (speaker : Person) (rate : Nat) : Prop :=
  speaker = «rabi» ∧ rate = 48+1

/-- Smallest whole number of pundeyon per year reaching fifty sela. -/
def covers (years rate : Nat) : Prop :=
  50*48 ≤ years*rate ∧ years*(rate-1) < 50*48

theorem oneExtra (q : Nat) (h : quotedRate «rabi» q) :
    covers 49 q ∧ 49*q = 50*48 + 1 ∧ ¬ covers 48 q ∧ ¬ covers 50 q := by
  rw [h.2]
  unfold covers
  decide

theorem ravConvention (o : Bool) (n q : Nat) (hn : yearCount «rav» o n)
    (hq : quotedRate «rabi» q) : covers n q ↔ o = true := by
  rw [hq.2]
  cases o <;> simp [yearCount, «rav», «shmuel-(amora)»] at hn <;>
    subst n <;> unfold covers <;> decide

theorem shmuelConvention (o : Bool) (n q : Nat) (hn : yearCount «shmuel-(amora)» o n)
    (hq : quotedRate «rabi» q) : covers n q ↔ o = false := by
  rw [hq.2]
  cases o <;> simp [yearCount, «rav», «shmuel-(amora)»] at hn <;>
    subst n <;> unfold covers <;> decide

def basePrice (years : Nat) : Nat :=
  if years < 2 then 50*48 else 49*years

theorem deduction (n : Nat) (hn : n ≤ 48) :
    (participant «rav» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (basePrice n < 50*48 ↔ n ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold basePrice
  split <;> omega

theorem reversal (years : Nat) (h : years > 0) :
    basePrice years > basePrice (years+1) ↔ years = 1 := by
  unfold basePrice
  split <;> split <;> omega

theorem fractionalYear (whole : Nat) (h : whole > 0)
    (months : Nat) (hm : 0 < months ∧ months < 12) :
    basePrice ((12*whole + months + 11)/12) = 49*(whole+1) := by
  unfold basePrice
  split <;> omega

theorem treasuryOption : basePrice 1 - basePrice 2 = 2302 ∧
    basePrice 2 = 2*48+2 := by
  decide

end Talmud.JubileeField
