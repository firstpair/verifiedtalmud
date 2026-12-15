import VerifiedTalmud.Catalog
/-! 18b:17. The flag says the animal is offspring of the substitute rather than the substitute itself; Rabbi Eliezer has the substitute of a guilt offering itself offered. The first flag says the animal is a substitute or its offspring to any generation, the second that the line began with a guilt offering; such animals graze until blemished, are sold, and the money goes to free-will offerings. -/
namespace Talmud.OffspringOfASubstituteGrazeForever
open Catalog

def words : List String := ["ומי", "אמר", "רבי", "אליעזר", "יקרב", "עולה", "הוא", "עצמו", "ורמינהו", "תמורת", "אשם", "ולד", "תמורה", "ולדן", "ולד", "ולדן", "עד", "סוף", "כל", "העולם", "ירעו", "עד", "שיסתאבו", "וימכר", "ויפלו", "דמיו", "לנדבה"]

abbrev offeredItself (p : Person) (isOffspring : Bool) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus») && !isOffspring
abbrev grazes (substituteLine guiltOffering : Bool) : Bool := substituteLine && guiltOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 8 = ["ומי", "אמר", "רבי", "אליעזר", "יקרב", "עולה", "הוא", "עצמו"]) ∧
    (offeredItself «rabbi-eliezer-b-hyrcanus» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 7 = ["עד", "סוף", "כל", "העולם", "ירעו", "עד", "שיסתאבו"]) ∧
    (grazes a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OffspringOfASubstituteGrazeForever
