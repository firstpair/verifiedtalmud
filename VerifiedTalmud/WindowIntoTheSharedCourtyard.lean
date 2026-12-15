import VerifiedTalmud.Catalog
/-! 59b:7–8. The first flag marks a courtyard belonging to partners, the second a courtyard belonging to someone else. The mishna bars a window into the shared courtyard whatever the other flag. The Gemara objects that a window into another person’s courtyard is barred too, so the bar holds for the other courtyard whatever the first flag. -/
namespace Talmud.WindowIntoTheSharedCourtyard
open Catalog

def paragraph7 : List String := ["מתני׳", "לא", "יפתח", "אדם", "חלונותיו", "לחצר", "השותפין", "לקח", "בית", "בחצר", "אחרת", "לא", "יפתחנה", "בחצר", "השותפין", "בנה", "עלייה", "על", "גבי", "ביתו", "לא", "יפתחנה", "לחצר", "השותפין", "אלא", "אם", "רצה", "בונה", "את", "החדר", "לפנים", "מביתו", "ובונה", "עלייה", "על", "גבי", "ביתו", "ופותחה", "לתוך", "ביתו:"]
def paragraph8 : List String := ["גמ׳", "מאי", "איריא", "לחצר", "השותפין", "אפילו", "לחצר", "חבירו", "נמי", "לא"]

def words : List String := paragraph7 ++ paragraph8
abbrev windowBarred (partnersCourtyard othersCourtyard : Bool) : Bool := partnersCourtyard || othersCourtyard

theorem textualCase (o : Bool) :
    ((words.drop 1).take 6 = ["לא", "יפתח", "אדם", "חלונותיו", "לחצר", "השותפין"]) ∧
    (windowBarred true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    ((words.drop 45).take 5 = ["אפילו", "לחצר", "חבירו", "נמי", "לא"]) ∧
    (windowBarred p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WindowIntoTheSharedCourtyard
