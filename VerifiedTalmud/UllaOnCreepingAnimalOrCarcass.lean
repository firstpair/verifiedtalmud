import VerifiedTalmud.Catalog
/-! 18b:14. The first flag says he knew he was impure, the second that he knew the source. Ulla resolves the contradiction: Rabbi Eliezer does not require knowledge of the source. Only the knowledge of being impure matters; the source, creeping animal or carcass, is the practical difference between the views. -/
namespace Talmud.UllaOnCreepingAnimalOrCarcass
open Catalog

def words : List String := ["וכן", "אמר", "עולא", "שרץ", "ונבלה", "איכא", "בינייהו", "דעולא", "רמי", "דרבי", "אליעזר", "אדרבי", "אליעזר", "ומשני", "מי", "א\"ר", "אליעזר", "בעינן", "עד", "דידע", "אי", "בשרץ", "איטמי", "אי", "בנבלה", "איטמי"]

abbrev liableForEliezer (knewImpurity knewSource : Bool) : Bool := knewImpurity

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 12 = ["מי", "א\"ר", "אליעזר", "בעינן", "עד", "דידע", "אי", "בשרץ", "איטמי", "אי", "בנבלה", "איטמי"]) ∧
    (liableForEliezer true false = true ∧ liableForEliezer false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["וכן", "אמר", "עולא", "שרץ", "ונבלה", "איכא", "בינייהו"]) ∧
    (liableForEliezer a b = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UllaOnCreepingAnimalOrCarcass
