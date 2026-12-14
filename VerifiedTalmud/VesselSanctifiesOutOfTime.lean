import VerifiedTalmud.Catalog
/-! 29b:1–2. The first flag marks an item placed at its proper time and the second the stricter rule of the teaching raised against it. The Gemara answers that out of time it is not sanctified for offering and is sanctified so as to be disqualified. -/
namespace Talmud.VesselSanctifiesOutOfTime
open Catalog

def paragraph1 : List String := ["נהדרה", "ונהדר", "ונקמצה", "ביממא", "הוא", "תני", "לה", "והוא", "אמר", "לה", "כלי", "שרת", "מקדשין", "אפילו", "שלא", "בזמנו"]
def paragraph2 : List String := ["מיתיבי", "זה", "הכלל", "כל", "הקרב", "ביום", "קדוש", "ביום", "וכל", "הקרב", "בלילה", "קדוש", "בלילה", "וכל", "הקרב", "בין", "ביום", "ובין", "בלילה", "קדוש", "בין", "ביום", "ובין", "בלילה", "קתני", "מיהת", "כל", "הקרב", "ביום", "קדוש", "ביום", "ביום", "אין", "בלילה", "לא", "דילמא", "אינו", "קדוש", "ליקרב", "אבל", "קדוש", "ליפסל"]

def words : List String := paragraph1 ++ paragraph2
abbrev sanctified (placedInTime strict : Bool) := !strict || placedInTime

theorem textualCase (p : Bool) :
    ((words.drop 10).take 6 = ["כלי", "שרת", "מקדשין", "אפילו", "שלא", "בזמנו"]) ∧
    (sanctified p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 19).take 10 = ["כל", "הקרב", "ביום", "קדוש", "ביום", "וכל", "הקרב", "בלילה", "קדוש", "בלילה"]) ∧
    (sanctified p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.VesselSanctifiesOutOfTime
