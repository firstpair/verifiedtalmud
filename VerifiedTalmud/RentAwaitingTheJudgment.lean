import VerifiedTalmud.Catalog
/-! 29a:17, 29a:18. In Rav Ashi’s reply to Rav Yeimar about Rava’s tenants, normalize rent to one unit. Assume an earlier payment to the possessor is lost if the other claimant wins. Holding the rent avoids this specific bias. Mar Zutra accepts a demand for two witnesses covering the days and nights of the three years. On the next page the court raises it independently for itinerant peddlers. -/
namespace Talmud.RentAwaitingTheJudgment
open Catalog

def paragraph17 : List String := ["א\"ל", "דייני", "דשפילי", "הכי", "דאיני", "מי", "לא", "עסקינן", "כגון", "דנקיטי", "אגר", "ביתא", "ואמרי", "למאן", "ליתביה"]
def paragraph18 : List String := ["אמר", "מר", "זוטרא", "ואי", "טעין", "ואמר", "ליתו", "תרי", "סהדי", "לאסהודי", "ליה", "דדר", "ביה", "תלת", "שני", "ביממא", "ובליליא", "טענתיה", "טענה"]
def context29ap16 : List String := ["אמר", "ליה", "רב", "יימר", "לרב", "אשי", "הני", "נוגעין", "בעדותן", "הן", "דאי", "לא", "אמרי", "הכי", "אמרינן", "להו", "זילו", "הבו", "ליה", "אגר", "ביתא", "להאי"]
def context29ap15 : List String := ["רבא", "אמר", "כגון", "דאתו", "בי", "תרי", "ואמרי", "אנן", "אגרינן", "מיניה", "ודרינן", "ביה", "תלת", "שנין", "ביממא", "ובליליא"]
def context29bp1 : List String := ["ומודי", "מר", "זוטרא", "ברוכלין", "המחזירין", "בעיירות", "דאע\"ג", "דלא", "טען", "טענינן", "ליה", "אנן"]
def words : List String := paragraph17 ++ paragraph18

def outlay (paid ownerWins : Bool) : Nat := if paid && ownerWins then 2 else 1
def requireNights (challenged itinerant : Bool) := challenged || itinerant

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((context29ap16.drop 2).take 2 = ["רב", "יימר"]) else
  if p = «rav-ashi» then decide ((context29ap16.drop 4).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((context29ap15.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «mar-zutra» then decide ((words.drop 15).take 3 = ["אמר", "מר", "זוטרא"]) else
  false

theorem equalStakes (paid : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["דנקיטי", "אגר", "ביתא", "ואמרי", "למאן", "ליתביה"]) ∧
    ((outlay paid true = outlay paid false ↔ paid = false)) := by
  refine ⟨by decide, ?_⟩
  cases paid <;> decide

theorem travelers (traveler : Bool) :
    (inPassage «mar-zutra» = true ∧
     (context29bp1.drop 3).take 3 = ["ברוכלין", "המחזירין", "בעיירות"] ∧
     (words.drop 21).take 11 = ["ליתו", "תרי", "סהדי", "לאסהודי", "ליה", "דדר", "ביה", "תלת", "שני", "ביממא", "ובליליא"]) ∧
    ((requireNights true traveler ≠ requireNights false traveler ↔ traveler = false)) := by
  refine ⟨by decide, ?_⟩
  cases traveler <;> decide

end Talmud.RentAwaitingTheJudgment
