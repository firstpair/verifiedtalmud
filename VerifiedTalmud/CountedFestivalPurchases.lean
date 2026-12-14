import VerifiedTalmud.Catalog
/-! 29b:6–7. Let t be the total number of items requested by count and e the eggs among them. Each of the shepherd, butcher, fattener and baker is given two alternatives. -/
namespace Talmud.CountedFestivalPurchases
open Catalog

def paragraph6 : List String := ["מתני׳", "הולך", "אדם", "אצל", "חנוני", "הרגיל", "אצלו", "ואומר", "לו", "תן", "לי", "ביצים", "ואגוזים", "במנין", "שכן", "דרך", "בעל", "הבית", "להיות", "מונה", "בתוך", "ביתו:"]
def paragraph7 : List String := ["גמ׳", "ת\"ר", "הולך", "אדם", "אצל", "רועה", "הרגיל", "אצלו", "ואומר", "לו", "תן", "לי", "גדי", "אחד", "או", "טלה", "אחד", "אצל", "טבח", "הרגיל", "אצלו", "ואומר", "לו", "תן", "לי", "כף", "אחת", "או", "ירך", "אחת", "אצל", "פטם", "הרגיל", "אצלו", "ואומר", "לו", "תן", "לי", "תור", "אחד", "או", "גוזל", "אחד", "אצל", "נחתום", "הרגיל", "אצלו", "ואומר", "לו", "תן", "לי", "ככר", "אחד", "או", "גלוסקא", "אחת"]

def words : List String := paragraph6 ++ paragraph7


theorem textualCase (e n t : Nat) :
    ((words.drop 9).take 5 = ["תן", "לי", "ביצים", "ואגוזים", "במנין"]) ∧
    (e + n = t → t - e = n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    ((words.drop 32).take 7 = ["תן", "לי", "גדי", "אחד", "או", "טלה", "אחד"] ∧
     (words.drop 71).take 7 = ["תן", "לי", "ככר", "אחד", "או", "גלוסקא", "אחת"]) ∧
    (k = 4 → 2 * k = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CountedFestivalPurchases
