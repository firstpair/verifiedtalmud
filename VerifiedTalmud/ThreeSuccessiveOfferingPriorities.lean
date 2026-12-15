import VerifiedTalmud.Catalog
/-! 89b:18–20. Rank only the cited offerings. Extra altar applications outweigh fixed value and higher sanctity outweighs accompanying bread. Place the nazirite ram with the thanks offering. Lower ranks come first. -/
namespace Talmud.ThreeSuccessiveOfferingPriorities
open Catalog

def paragraph18 : List String := ["חטאת", "קודמת", "כו':", "אדרבה", "אשם", "קדים", "שכן", "יש", "לו", "קיצבה", "אפ\"ה", "ריבוי", "דמזבח", "עדיף:"]
def paragraph19 : List String := ["אשם", "קודם", "לתודה", "כו':", "אדרבה", "התודה", "ואיל", "נזיר", "קדמי", "שכן", "טעונין", "לחם", "אפ\"ה", "קדשי", "קדשים", "עדיפי:"]
def paragraph20 : List String := ["תודה", "ואיל", "נזיר", "כו':", "אדרבה", "שלמים", "קדמי", "שכן", "ישנן", "בציבור", "כביחיד", "אפילו", "הכי", "נאכלין", "ליום", "אחד", "עדיפי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev priority (altar sacred oneDay : Bool) : Nat := if altar then 0 else if sacred then 1 else if oneDay then 2 else 3
abbrev sinRank := priority true true true
abbrev guiltRank := priority false true true
abbrev thanksRank := priority false false true
abbrev peaceRank := priority false false false

theorem textualCase  :
    ((words.drop 11).take 3 = ["ריבוי", "דמזבח", "עדיף:"] ∧
     (words.drop 27).take 3 = ["קדשי", "קדשים", "עדיפי:"]) ∧
    (sinRank < guiltRank ∧ guiltRank < thanksRank) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 3 = ["תודה", "ואיל", "נזיר"] ∧
     (words.drop 41).take 6 = ["אפילו", "הכי", "נאכלין", "ליום", "אחד", "עדיפי"]) ∧
    (thanksRank < peaceRank ∧ sinRank < peaceRank ∧ guiltRank < peaceRank) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSuccessiveOfferingPriorities
