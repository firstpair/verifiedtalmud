import VerifiedTalmud.Catalog
/-! 63a:13. He may retract, since he made the agent one for delivery; the flag marks words of delivery as against “acquire” or “receive”. He may not retract, in Rabbi Natan’s view as in the first tanna’s, who does not let him retract in either case. -/
namespace Talmud.DeliverItToHerOrAcquireForHer
open Catalog

def words : List String := ["ת\"ר", "התקבל", "לי", "גיטי", "ואשתך", "אמרה", "התקבל", "לי", "גיטי", "והוא", "אומר", "הולך", "ותן", "לה", "זכי", "לה", "והתקבל", "לה", "רצה", "לחזור", "לא", "יחזור", "ר'", "נתן", "אומר", "הולך", "ותן", "לה", "רצה", "לחזור", "יחזור", "זכי", "לה", "והתקבל", "לה", "רצה", "לחזור", "לא", "יחזור"]

abbrev mayRetract (sage : Person) (deliverWords : Bool) : Bool := decide (sage = «rabbi-natan-habavli») && deliverWords

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 23).take 2 = ["נתן", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 25).take 6 = ["הולך", "ותן", "לה", "רצה", "לחזור", "יחזור"]) ∧
    (mayRetract «rabbi-natan-habavli» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 14).take 8 = ["זכי", "לה", "והתקבל", "לה", "רצה", "לחזור", "לא", "יחזור"]) ∧
    (mayRetract «rabbi-natan-habavli» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeliverItToHerOrAcquireForHer
