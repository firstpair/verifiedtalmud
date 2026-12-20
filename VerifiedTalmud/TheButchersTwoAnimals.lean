import VerifiedTalmud.Catalog
/-! 94b:15. In the first version of the reply on the following side, restrict the counterexample to the two animals in the story. Even accepting a particular claim as true, the status of the other lot is an independent premise for a universal restriction. The second version questions the claim itself because it could have been meant to upset the listener. Model the evidentiary test as requiring both knowledge and sincerity. Even a sound report about one animal would leave the separate market issue. -/
namespace Talmud.TheButchersTwoAnimals
open Catalog

def words : List String := ["ההוא", "טבחא", "דא\"ל", "לחבריה"]
def context95ap1 : List String := ["אי", "הוות", "פייסת", "מינאי", "מי", "לא", "ספיי", "לך", "משור", "של", "פטם", "דעבדי", "אתמול", "א\"ל", "אכלי", "משופרי", "שופרי", "א\"ל", "מנלך", "א\"ל", "דזבן", "פלוני", "עובד", "כוכבים", "וספא", "לי", "א\"ל", "תרי", "עבדי", "וההוא", "טרפה", "הוה"]
def context95ap2 : List String := ["אמר", "רבי", "בשביל", "שוטה", "זה", "שעשה", "שלא", "כהוגן", "אנו", "נאסור", "כל", "המקולין"]
def context95ap4 : List String := ["איכא", "דאמרי", "אמר", "רבי", "מפני", "שוטה", "זה", "דאיכוון", "לצעוריה", "לחבריה", "אנו", "נאסור", "כל", "המקולין"]


def marketClaim (first second : Bool) := first && second
def report (known sincere : Bool) := known && sincere

theorem twoLots (other : Bool) :
    ((context95ap1.drop 27).take 5 = ["תרי", "עבדי", "וההוא", "טרפה", "הוה"] ∧
     (context95ap2.drop 8).take 4 = ["אנו", "נאסור", "כל", "המקולין"] ∧
     (words.drop 0).take 2 = ["ההוא", "טבחא"]) ∧
    (marketClaim true other = other ∧ marketClaim true false = false) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem credibility (knows sincere : Bool) :
    ((context95ap1.drop 27).take 5 = ["תרי", "עבדי", "וההוא", "טרפה", "הוה"] ∧
     (context95ap2.drop 8).take 4 = ["אנו", "נאסור", "כל", "המקולין"] ∧
     (context95ap4.drop 7).take 3 = ["דאיכוון", "לצעוריה", "לחבריה"] ∧
     (words.drop 2).take 2 = ["דא\"ל", "לחבריה"]) ∧
    ((report knows true ≠ report knows false ↔ knows = true) ∧ marketClaim (report knows sincere) false = false) := by
  refine ⟨by decide, ?_⟩
  cases knows <;> cases sincere <;> decide

end Talmud.TheButchersTwoAnimals
