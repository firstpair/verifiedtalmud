import VerifiedTalmud.Catalog
/-! 83b:12–14. Detached fat does not putrefy, but its red veins do. The first flag says red veins are present, the second that the man is wholly righteous. Rabbi Elazar son of Rabbi Shimon, whose fat this was, is not named in the Hebrew of these paragraphs. Here the red veins did not putrefy, the sign of a righteous man. A similar event happened to Rabbi Yishmael son of Rabbi Yosei. -/
namespace Talmud.RedVeinsThatDidNotPutrefy
open Catalog

def paragraph12 : List String := ["ואפי'", "הכי", "לא", "מייתבא", "דעתיה", "אשקיוהו", "סמא", "דשינתא", "ועיילוהו", "לביתא", "דשישא", "וקרעו", "לכריסיה", "הוו", "מפקו", "מיניה", "דיקולי", "דיקולי", "דתרבא", "ומותבי", "בשמשא", "בתמוז", "ואב", "ולא", "מסרחי"]
def paragraph13 : List String := ["כל", "תרבא", "נמי", "לא", "סריח", "כל", "תרבא", "לא", "סריח", "שורייקי", "סומקי", "מסריח", "הכא", "אף", "על", "גב", "דאיכא", "שורייקי", "סומקי", "לא", "מסריח", "קרי", "אנפשיה", "(תהלים", "טז,", "ט)", "אף", "בשרי", "ישכון", "לבטח"]
def paragraph14 : List String := ["ואף", "ר'", "ישמעאל", "ברבי", "יוסי", "מטא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev putrefies (redVeins righteous : Bool) : Bool := redVeins && !righteous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 55).take 5 = ["ואף", "ר'", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 30).take 7 = ["כל", "תרבא", "לא", "סריח", "שורייקי", "סומקי", "מסריח"]) ∧
    (putrefies false r = false ∧ putrefies true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 37).take 9 = ["הכא", "אף", "על", "גב", "דאיכא", "שורייקי", "סומקי", "לא", "מסריח"]) ∧
    (putrefies true true = false ∧ putrefies true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.RedVeinsThatDidNotPutrefy
