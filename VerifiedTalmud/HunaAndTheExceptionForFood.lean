import VerifiedTalmud.Catalog
/-! 12b:2–3. In the objection to Rav Huna, the loss exception is limited to detached produce. In a model including the separate exception for lack of food, changing only the risk matters precisely for detached produce when food is available. For standing grain the food exception can allow the harvest while threshing with cattle remains excluded. Risk of losing the crop alone never produces that combination. -/
namespace Talmud.HunaAndTheExceptionForFood
open Catalog

def paragraph2 : List String := ["רב", "הונא", "חצדו", "ליה", "חצדא", "במועדא", "איתיביה", "רבה", "בר", "רב", "הונא", "לרב", "הונא", "טוחנין", "קמח", "במועד", "לצורך", "המועד", "ושלא", "לצורך", "המועד", "אסור", "דבר", "שאבוד", "במועד", "מותר", "לעשותו", "במועד", "דבר", "שאינו", "אבוד", "במועד", "אסור"]
def paragraph3 : List String := ["במה", "דברים", "אמורים", "בתלושין", "מן", "הקרקע", "אבל", "מחובר", "לקרקע", "אפי'", "כולו", "אבוד", "אסור", "ואם", "אין", "לו", "מה", "יאכל", "קוצר", "ומעמר", "ודש", "וזורה", "ובורר", "וטוחן", "ובלבד", "שלא", "ידוש", "בפרות"]

def words : List String := paragraph2 ++ paragraph3
def lossRule (cut danger : Bool) := cut && danger
def harvest (cut danger hunger : Bool) := lossRule cut danger || hunger

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 7).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (cut hunger : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 7 = ["איתיביה", "רבה", "בר", "רב", "הונא", "לרב", "הונא"] ∧
     (words.drop 36).take 3 = ["בתלושין", "מן", "הקרקע"] ∧
     (words.drop 39).take 3 = ["אבל", "מחובר", "לקרקע"] ∧
     (words.drop 46).take 6 = ["ואם", "אין", "לו", "מה", "יאכל", "קוצר"]) ∧
    (harvest cut false hunger ≠ harvest cut true hunger ↔ cut = true ∧ hunger = false) := by
  refine ⟨by decide, ?_⟩
  cases cut <;> cases hunger <;> decide

theorem consequence (risk hungry cattle : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 46).take 8 = ["ואם", "אין", "לו", "מה", "יאכל", "קוצר", "ומעמר", "ודש"] ∧
     (words.drop 57).take 4 = ["ובלבד", "שלא", "ידוש", "בפרות"]) ∧
    ((harvest false risk hungry = true ∧ (harvest false risk hungry && !cattle) = false) ↔ hungry = true ∧ cattle = true) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> cases hungry <;> cases cattle <;> decide

end Talmud.HunaAndTheExceptionForFood
