import VerifiedTalmud.Catalog
/-! 107b:12–13. The flags mark a place outside the camp and a place fit for slaughter of some offerings. The verse speaks of outside the camp; the baraita limits liability to such a place. Same flags. The south is unfit for offerings of the most sacred order but fit for those of lesser sanctity, so slaughter there does not count as outside. -/
namespace Talmud.SouthernSideNotOutsideTheCamp
open Catalog

def paragraph12 : List String := ["אי", "במחנה", "יכול", "השוחט", "עולה", "בדרום", "יהא", "חייב", "ת\"ל", "או", "אל", "מחוץ", "למחנה"]
def paragraph13 : List String := ["מה", "חוץ", "למחנה", "מיוחד", "שאין", "ראוי", "לשחיטת", "קדשים", "ולשחיטת", "כל", "זבח", "יצא", "דרום", "שאע\"פ", "שאין", "ראוי", "לשחיטת", "קדשי", "קדשים", "ראוי", "לשחיטת", "קדשים", "קלים"]

def words : List String := paragraph12 ++ paragraph13
abbrev liableOutside (outsideCamp fitForSome : Bool) : Bool := outsideCamp && !fitForSome

theorem textualCase (o : Bool) :
    ((words.drop 8).take 5 = ["ת\"ל", "או", "אל", "מחוץ", "למחנה"]) ∧
    (liableOutside o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 32).take 4 = ["ראוי", "לשחיטת", "קדשים", "קלים"]) ∧
    (liableOutside o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SouthernSideNotOutsideTheCamp
