import VerifiedTalmud.Catalog
/-! 9b:24. The question continues on 10a. For Rabbi Yehuda distinguish the offering count from the proposed resumption of unused days of purity after the interruption. Count days from the end of the second impurity interval. Compare the competing reading at 10a:2. The two totals differ exactly when part of the first period remains. Neither option is presented here as a ruling. -/
namespace Talmud.TwoBirthsAndTwoPurityPeriods
open Catalog

def words : List String := ["איבעיא", "להו"]

def context10ap1 : List String := ["בטומאה", "מה", "לי", "א\"ר", "יהודה", "מי", "אמרינן", "עד", "כאן", "לא", "קא\"ל", "ר'", "יהודה", "ולד", "שני", "כמאן", "דליתיה", "דמי", "אלא", "לענין", "קרבן", "כיון", "דלא", "יצאה", "שעה", "שראויה", "להקריב", "בה", "קרבן", "הואיל", "וכן", "ולד", "שני", "כמאן", "דליתיה", "דמי", "אבל", "לענין", "טומאה", "וטהרה", "אימא", "סבירא", "ליה", "כמאן", "דאיתיה", "דמי", "ומפסקא", "טומאה", "דשני", "וממלא", "יומי", "טהרה", "דראשון", "והדר", "מונה", "יומי", "טהרה", "לשני"]
def context10ap2 : List String := ["או", "דלמא", "לרבי", "יהודה", "חומרא", "הוא", "דאית", "ליה", "אבל", "הכא", "קולא", "הוא", "וקולא", "לית", "ליה"]
def availableDays (resume : Bool) (unused newDays : Nat) :=
  (if resume then unused else 0) + newDays
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context10ap1.drop 3).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase (u n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (((context10ap1.drop 46).take 7 = ["ומפסקא", "טומאה", "דשני", "וממלא", "יומי", "טהרה", "דראשון"] ∧ (context10ap2.drop 8).take 7 = ["אבל", "הכא", "קולא", "הוא", "וקולא", "לית", "ליה"]) ∧ (availableDays true u n = availableDays false u n + u)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [availableDays, Nat.add_comm]

theorem consequence (u n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (((context10ap1.drop 46).take 7 = ["ומפסקא", "טומאה", "דשני", "וממלא", "יומי", "טהרה", "דראשון"] ∧ (context10ap2.drop 8).take 7 = ["אבל", "הכא", "קולא", "הוא", "וקולא", "לית", "ליה"]) ∧ (availableDays false u n < availableDays true u n ↔ 0 < u)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [availableDays]

end Talmud.TwoBirthsAndTwoPurityPeriods
