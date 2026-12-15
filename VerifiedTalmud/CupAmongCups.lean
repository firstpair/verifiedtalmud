import VerifiedTalmud.Catalog
/-! 79b:11–12. The first flag marks Rabbi Eliezer’s view, the second that one cup has already been offered; for him all the cups are then offered, while the Sages pour out the rest even if all but one were offered. He places the mixture above, regarding the lower blood there as water, and then again below. The first flag marks placing above, the second placing again below; both are done. -/
namespace Talmud.CupAmongCups
open Catalog

def paragraph11 : List String := ["מתני׳", "דם", "תמימים", "בדם", "בעלי", "מומין", "ישפך", "לאמה", "כוס", "בכוסות", "רבי", "אליעזר", "אומר", "אם", "קרב", "כוס", "אחד", "יקרבו", "כל", "הכוסות", "וחכמים", "אומרים", "אפילו", "קרבו", "כולן", "חוץ", "מאחד", "מהן", "ישפך", "לאמה"]
def paragraph12 : List String := ["הניתנין", "למטה", "שנתערבו", "בניתנין", "למעלה", "רבי", "אליעזר", "אומר", "יתן", "למעלה", "ורואה", "אני", "את", "התחתונים", "מלמעלן", "כאילו", "הם", "מים", "ויחזור", "ויתן", "למטה", "וחכמים", "אומרים", "ישפך", "לאמה", "ואם", "לא", "נמלך", "ונתן", "כשר"]

def words : List String := paragraph11 ++ paragraph12
abbrev offerRest (followsEliezer oneOffered : Bool) := followsEliezer && oneOffered
abbrev placesTwice (aboveFirst belowAgain : Bool) := aboveFirst && belowAgain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 7 = ["אם", "קרב", "כוס", "אחד", "יקרבו", "כל", "הכוסות"]) ∧
    (offerRest true o = o ∧ offerRest false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 40).take 8 = ["ורואה", "אני", "את", "התחתונים", "מלמעלן", "כאילו", "הם", "מים"]) ∧
    (placesTwice a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CupAmongCups
