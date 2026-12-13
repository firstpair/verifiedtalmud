import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 10:3:2, the regional customs after the dispute over the extra dinar.
DISPUTE: the text asks, without there answering, whether the same wedding-night
qualification would carry over to spices. Keep both possible readings.
MODELING: compare recovery from the listed assets alone in each region.
All values are nonnegative whole units after valuation. An amount here refers
to an outstanding claim, not the reserve for the sons considered earlier.
-/

namespace Talmud.RegionalKetubot
open Catalog

structure Goods where
  bronze : Nat
  bridalCovers : Nat
  otherCovers : Nat
  camels : Nat
  bridalSpices : Nat
  otherSpices : Nat

def available (authority : Person) (extendRestriction : Bool) (g : Goods) : Nat :=
  if authority = «rav» then g.bronze + g.bridalCovers + g.otherCovers
  else if authority = «rabbi-yochanan-b-napacha» then g.bronze + g.bridalCovers
  else if authority = «rabbi-yonatan» then
    g.camels + g.bridalSpices + if extendRestriction then 0 else g.otherSpices
  else 0

theorem syrianLimit (g : Goods) (debt : Nat) :
    (debt ≤ available «rav» false g ∧
      ¬debt ≤ available «rabbi-yochanan-b-napacha» false g) ↔
    0 < debt - (g.bronze + g.bridalCovers) ∧
      debt - (g.bronze + g.bridalCovers) ≤ g.otherCovers := by
  simp [available, «rav», «rabbi-yochanan-b-napacha»]
  omega

theorem arabianAmbiguity (g : Goods) :
    (∀ debt, (debt ≤ available «rabbi-yonatan» false g ↔
      debt ≤ available «rabbi-yonatan» true g)) ↔ g.otherSpices = 0 := by
  simp [available, «rav», «rabbi-yochanan-b-napacha», «rabbi-yonatan»]
  constructor
  · intro h
    have edge := h (g.camels + g.bridalSpices + g.otherSpices)
    omega
  · intro h
    simp [h]

theorem uncertainRecovery (g : Goods) (debt : Nat) :
    (∀ mode, debt ≤ available «rabbi-yonatan» mode g) ↔
      debt - g.camels ≤ g.bridalSpices := by
  simp [available, «rav», «rabbi-yochanan-b-napacha», «rabbi-yonatan»]
  omega

theorem regionalAgreement (g : Goods)
    (same : available «rav» false g = available «rabbi-yonatan» false g) :
    (available «rabbi-yochanan-b-napacha» false g =
      available «rabbi-yonatan» true g) ↔ g.otherCovers = g.otherSpices := by
  simp [available, «rav», «rabbi-yochanan-b-napacha», «rabbi-yonatan»] at *
  omega

theorem strongestWitness (base excluded : Nat) (h : 0 < excluded) :
    ∃ a b : Goods, available «rabbi-yonatan» false a =
      available «rabbi-yonatan» false b ∧
      available «rabbi-yonatan» true a = base ∧
      available «rabbi-yonatan» true b = base + excluded ∧
      available «rabbi-yonatan» true a < available «rabbi-yonatan» true b := by
  refine ⟨⟨0,0,0,base,0,excluded⟩, ⟨0,0,0,base,excluded,0⟩, ?_⟩
  simp [available, «rav», «rabbi-yochanan-b-napacha», «rabbi-yonatan», h]

end Talmud.RegionalKetubot
