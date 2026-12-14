import VerifiedTalmud.Catalog
/-! 111b:5. Take an otherwise covered knot and model the one-hand exception independently of whether one ties or unties it. Exemption does not imply permission. If both knots belong to covered classes, their outcomes differ exactly when only one can be undone with one hand. -/
namespace Talmud.MeirOneHandExemption
open Catalog

def words : List String := ["מתני׳", "ואלו", "קשרים", "שחייבין", "עליהן", "קשר", "הגמלין", "וקשר", "הספנין", "וכשם", "שהוא", "חייב", "על", "קישורן", "כך", "הוא", "חייב", "על", "היתרן", "ר\"מ", "אומר", "כל", "קשר", "שהוא", "יכול", "להתירו", "באחת", "מידיו", "אין", "חייבין", "עליו:"]

abbrev obligation (covered oneHand : Bool) := covered && !oneHand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 19).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 10 = ["וכשם", "שהוא", "חייב", "על", "קישורן", "כך", "הוא", "חייב", "על", "היתרן"] ∧
     (words.drop 19).take 12 = ["ר\"מ", "אומר", "כל", "קשר", "שהוא", "יכול", "להתירו", "באחת", "מידיו", "אין", "חייבין", "עליו:"]) ∧
    (obligation c h ≠ c ↔ c = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 4 = ["קשר", "הגמלין", "וקשר", "הספנין"] ∧
     (words.drop 26).take 5 = ["באחת", "מידיו", "אין", "חייבין", "עליו:"]) ∧
    (obligation true a ≠ obligation true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MeirOneHandExemption
