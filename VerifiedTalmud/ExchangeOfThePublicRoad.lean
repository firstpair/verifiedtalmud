import VerifiedTalmud.Catalog
/-! 99b:8. The first component records public use of the offered route, the second continued public use of the old one. In the blocked exchange the landowner loses the new path without recovering the original. Rav Zevid reports a general precaution against circuitous substitutes. Rav Mesharshiyya requires an actual detour. Hold the gift of the alternative path fixed. -/
namespace Talmud.ExchangeOfThePublicRoad
open Catalog

def words : List String := ["מתני׳", "מי", "שהיתה", "דרך", "הרבים", "עוברת", "לתוך", "שדהו", "נטלה", "ונתן", "להם", "מן", "הצד", "מה", "שנתן", "נתן", "ושלו", "לא", "הגיעו"]

def context99bp11 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "גזירה", "שמא", "יתן", "להן", "דרך", "עקלתון", "רב", "משרשיא", "משמיה", "דרבא", "אמר", "בנותן", "להם", "דרך", "עקלתון"]
def paths (gift barsRecovery : Bool) := (gift, !gift || barsRecovery)
def bar (preventive winding : Bool) := preventive || winding
def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((context99bp11.drop 0).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rava» then decide ((context99bp11.drop 3).take 2 = ["משמיה", "דרבא"]) else
  if p = «rav-mesharshiya» then decide ((context99bp11.drop 11).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (gift blocked : Bool) :
    ((words.drop 8).take 5 = ["נטלה", "ונתן", "להם", "מן", "הצד"] ∧
     (words.drop 13).take 6 = ["מה", "שנתן", "נתן", "ושלו", "לא", "הגיעו"]) ∧
    (paths gift blocked = (true,true) ↔ gift = true ∧ blocked = true) := by
  refine ⟨by decide, ?_⟩
  cases gift <;> cases blocked <;> decide

theorem consequence (winding : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 16).take 3 = ["ושלו", "לא", "הגיעו"]) ∧
    (((context99bp11.drop 5).take 6 = ["גזירה", "שמא", "יתן", "להן", "דרך", "עקלתון"] ∧ (context99bp11.drop 16).take 4 = ["בנותן", "להם", "דרך", "עקלתון"]) ∧ (paths true (bar true winding) ≠ paths true (bar false winding) ↔ winding = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases winding <;> decide

end Talmud.ExchangeOfThePublicRoad
