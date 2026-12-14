import VerifiedTalmud.Catalog
/-! 24b:14. The first flag marks the end of the trial, the second a kinyan made to confirm the acceptance of a disqualified judge or witness. The question is a litigant who confirmed the acceptance by a kinyan before the verdict. Rav Ḥanina bar Shelemya is taken to be the catalog’s Rav Ḥananya bar Shelemya, Rav’s student. He sent back that the litigant may not retract. Before the verdict, without a kinyan, retraction is possible. -/
namespace Talmud.ShmuelOnRetractingAfterAKinyan
open Catalog

def words : List String := ["בסורא", "מתני", "הכי", "בפומבדיתא", "מתני", "הכי", "א\"ר", "חנינא", "בר", "שלמיה", "שלחו", "ליה", "מבי", "רב", "לשמואל", "ילמדנו", "רבינו", "לפני", "גמר", "דין", "וקנו", "מידו", "מאי", "שלח", "להו", "אין", "לאחר", "קניין", "כלום:"]

abbrev mayRetract (afterVerdict madeKinyan : Bool) := !afterVerdict && !madeKinyan

def inPassage (p : Person) : Bool :=
  if p = «rav-chananiyah-b-shelemya» then decide ((words.drop 7).take 3 = ["חנינא", "בר", "שלמיה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["לשמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 6 = ["לפני", "גמר", "דין", "וקנו", "מידו", "מאי"]) ∧
    (mayRetract a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 2 = ["ילמדנו", "רבינו"]) ∧
    (mayRetract false false = true ∧ mayRetract true k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ShmuelOnRetractingAfterAKinyan
