import VerifiedTalmud.Catalog
/-! 11a:12. Apply Rabbi Shimon’s comparison under the Sages’ treatment of a guilt offering. A change of designation invalidates the sinner’s meal offering and leaves the voluntary one fit. Provisionally transfer Rabbi Eliezer’s stricter rule for a guilt offering. Both routes now give the same outcome, explaining the question about another use for the parallel. -/
namespace Talmud.TwoKindsOfMealOffering
open Catalog

def words : List String := ["בשלמא", "לרבנן", "דאמרי", "אשם", "ששחטו", "שלא", "לשמו", "כשר", "היינו", "דאיתקש", "מנחה", "לחטאת", "מנחה", "לאשם"]
def context11ap13 : List String := ["דתניא", "רבי", "שמעון", "אומר", "(ויקרא", "ו,", "י)", "קדש", "קדשים", "היא", "כחטאת", "וכאשם", "מנחת", "חוטא", "הרי", "היא", "כחטאת", "לפיכך", "קמצה", "שלא", "לשמה", "פסולה", "מנחת", "נדבה", "הרי", "היא", "כאשם", "לפיכך", "קמצה", "שלא", "לשמה", "כשרה"]
def context11ap14 : List String := ["אלא", "לרבי", "אליעזר", "למאי", "הלכתא", "איתקש", "מנחה", "לחטאת", "ומנחה", "לאשם"]


def fit (voluntary changed guiltFit : Bool) := !changed || (voluntary && guiltFit)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context11ap13.drop 1).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context11ap14.drop 2).take 1 = ["אליעזר"]) else
  false

theorem comparisonUnderTheSages (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context11ap13.drop 12).take 5 = ["מנחת", "חוטא", "הרי", "היא", "כחטאת"] ∧
     (context11ap13.drop 22).take 5 = ["מנחת", "נדבה", "הרי", "היא", "כאשם"] ∧
     (words.drop 8).take 6 = ["היינו", "דאיתקש", "מנחה", "לחטאת", "מנחה", "לאשם"]) ∧
    (fit false c true ≠ fit true c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem lossOfContrast (v c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 5 = ["אשם", "ששחטו", "שלא", "לשמו", "כשר"]) ∧
    (fit true c false = fit false c false ∧ (fit v c false ≠ fit v c true ↔ v = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> decide

end Talmud.TwoKindsOfMealOffering
