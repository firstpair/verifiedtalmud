import VerifiedTalmud.Catalog
/-! 69b:9. Under a consecutive reading, the three-year stay and the two years in Jerusalem give a five-year span in the chronology used in the discussion of Ahithophel. If both stays fall within a forty-year span, the two stays alone leave thirty-five years of that span unaccounted for. The verse need not be read as adding forty new years. -/
namespace Talmud.AbsalomTwoIntervals
open Catalog

def words : List String := ["ויהי", "שם", "שלש", "שנים", "וכתיב", "(שמואל", "ב", "יד,", "כח)", "וישב", "אבשלום", "בירושלים", "שנתים", "ימים", "ופני", "המלך", "לא", "ראה", "וכתיב", "(שמואל", "ב", "טו,", "ז)", "ויהי", "מקץ", "ארבעים", "שנה", "ויאמר", "אבשלום", "אל", "המלך", "אלכה", "נא", "(ואשלמה)", "את", "נדרי", "אשר", "נדרתי", "לה'", "בחברון", "וכתיב", "(שמואל", "ב", "יז,", "כג)", "ואחיתופל", "ראה", "כי", "לא", "נעשתה", "עצתו", "ויחבש", "את", "החמור", "ויקם", "וילך", "אל", "ביתו", "(ו)אל", "עירו", "ויצו", "אל", "ביתו", "ויחנק"]

def chronology (start middle finish : Nat) := middle = start+3 ∧ finish = middle+2

def inPassage (p : Person) : Bool :=
  if p = «absalom» then decide ((words.drop 10).take 1 = ["אבשלום"]) else
  if p = «achitofel» then decide ((words.drop 45).take 1 = ["ואחיתופל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «absalom» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 0).take 4 = ["ויהי", "שם", "שלש", "שנים"] ∧
     (words.drop 9).take 9 = ["וישב", "אבשלום", "בירושלים", "שנתים", "ימים", "ופני", "המלך", "לא", "ראה"]) ∧
    (chronology a b c → c-a = 5) := by
  refine ⟨by decide, ?_⟩
  unfold chronology
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «absalom» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 0).take 4 = ["ויהי", "שם", "שלש", "שנים"] ∧
     (words.drop 12).take 2 = ["שנתים", "ימים"] ∧
     (words.drop 23).take 4 = ["ויהי", "מקץ", "ארבעים", "שנה"]) ∧
    (chronology a b c → d = 40 → d - (c-a) = 35) := by
  refine ⟨by decide, ?_⟩
  unfold chronology
  omega

end Talmud.AbsalomTwoIntervals
