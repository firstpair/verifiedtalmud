import VerifiedTalmud.Catalog
/-! 50b:19. Measure depth in whole handbreadths. The teaching Rava cites exempts death in a pit shallower than ten. -/
namespace Talmud.ShallowPitObjection
open Catalog

def words : List String := ["איתיביה", "רבא", "לרב", "נחמן", "היו", "פחותין", "מעשרה", "טפחים", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "מאי", "טעמא", "לאו", "משום", "דלית", "ביה", "חבטה"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 4 = ["היו", "פחותין", "מעשרה", "טפחים"]) ∧
    (d < 10 → d ≤ 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 7 = ["ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור"]) ∧
    (d < 10 → ¬ (10 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShallowPitObjection
