import VerifiedTalmud.Catalog
/-! 163b:3. Line counts for the reported distinction. Two lines suffice before witnesses and one line before certification to invalidate for space. -/
namespace Talmud.OneLineGapPosition
open Catalog

def words : List String := ["ורבי", "יוחנן", "אמר", "לא", "שנו", "אלא", "בין", "העדים", "לכתב", "אבל", "בין", "עדים", "לאשרתא", "אפילו", "שיטה", "אחת", "פסול"]

def invalidGap (certification : Bool) (n : Nat) : Prop :=
  if certification then 1 ≤ n else 2 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem exactGap (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 3 = ["בין", "העדים", "לכתב"] ∧
     (words.drop 9).take 8 = ["אבל", "בין", "עדים", "לאשרתא", "אפילו", "שיטה", "אחת", "פסול"]) ∧
    ((invalidGap true n ∧ ¬ invalidGap false n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [invalidGap]
  omega

theorem monotone (s : Bool) (m n : Nat) (h : m ≤ n) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["אפילו", "שיטה", "אחת", "פסול"]) ∧
    (invalidGap s m → invalidGap s n) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [invalidGap] <;> omega

end Talmud.OneLineGapPosition
