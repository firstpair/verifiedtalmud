import VerifiedTalmud.Catalog
/-! 19b:15. Count each loss once in common monetary units. For ordinary consumption the owner pays the whole loss. For the ordinary meat consumption described here an equal loss carries the same full award. -/
namespace Talmud.FullLossForOrdinaryEatingAndDrinking
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "השן", "מועדת", "לאכול", "את", "הראוי", "לה", "כיצד", "בהמה", "שנכנסה", "לחצר", "הניזק", "ואכלה", "אוכלין", "הראויין", "לה", "ושתתה", "משקין", "הראויין", "לה", "משלם", "נזק", "שלם", "וכן", "חיה", "שנכנסה", "לחצר", "הניזק", "וטרפה", "בהמה", "ואכלה", "בשר", "משלם", "נזק", "שלם"]

abbrev due121 (food drink meat : Nat) := food + drink + meat

theorem textualCase (f d : Nat) :
    ((words.drop 10).take 4 = ["בהמה", "שנכנסה", "לחצר", "הניזק"] ∧
     (words.drop 14).take 11 = ["ואכלה", "אוכלין", "הראויין", "לה", "ושתתה", "משקין", "הראויין", "לה", "משלם", "נזק", "שלם"]) ∧
    (due121 f d 0 = f + d) := by
  refine ⟨by decide, ?_⟩
  unfold due121
  omega

theorem consequence (m f d : Nat) :
    ((words.drop 25).take 5 = ["וכן", "חיה", "שנכנסה", "לחצר", "הניזק"] ∧
     (words.drop 32).take 5 = ["ואכלה", "בשר", "משלם", "נזק", "שלם"]) ∧
    (m = f + d → due121 0 0 m = due121 f d 0) := by
  refine ⟨by decide, ?_⟩
  unfold due121
  omega

end Talmud.FullLossForOrdinaryEatingAndDrinking
