import VerifiedTalmud.Catalog
import VerifiedTalmud.AshiAndTheLimitOfUnintendedResults
import VerifiedTalmud.AnotherMyrtleAndPreparation
/-! 33b:12. Use the local reading Eliezer son of Rabbi Shimon under the catalog entry Elazar son of Shimon as in the earlier proof. Restrict the intention to eating versus preparation. Necessarily preparing a new usable branch is the obstacle to the appeal in Rav Ashi’s explanation. Abaye and Rava raise inevitability. In the earlier models, changing availability alone matters just when the berries were taken for food and the amount would have sufficed for preparation. -/
namespace Talmud.ReconcilingTheTwoMyrtleTests
open Catalog

def words : List String := ["הב\"ע", "דאית", "ליה", "הושענא", "אחריתי"]
def context33bp10 : List String := ["אמר", "רב", "אשי", "כגון", "שלקטן", "לאכילה", "ור'", "אליעזר", "בר'", "שמעון", "סבר", "לה", "כאבוה", "דאמר", "דבר", "שאין", "מתכוין", "מותר"]
def context33bp11 : List String := ["והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מודה", "ר\"ש", "בפסיק", "רישיה", "ולא", "ימות"]


open AshiAndTheLimitOfUnintendedResults AnotherMyrtleAndPreparation

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context33bp10.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((context33bp10.drop 6).take 4 = ["ור'", "אליעזר", "בר'", "שמעון"]) else
  if p = «abaye» then decide ((context33bp11.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context33bp11.drop 2).take 1 = ["ורבא"]) else
  if p = «shimon-bar-yochai» then decide ((context33bp11.drop 5).take 2 = ["מודה", "ר\"ש"]) else
  false

theorem sameTest (food other enough : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["הב\"ע", "דאית", "ליה", "הושענא", "אחריתי"]) ∧
    (appeal (!food) (completes other enough) = !obstacle food other enough) := by
  refine ⟨by decide, ?_⟩
  cases food <;> cases other <;> cases enough <;> decide

theorem exactDifference (f e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 4 = ["דאית", "ליה", "הושענא", "אחריתי"]) ∧
    (appeal (!f) (completes true e) ≠ appeal (!f) (completes false e) ↔ f = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

end Talmud.ReconcilingTheTwoMyrtleTests
