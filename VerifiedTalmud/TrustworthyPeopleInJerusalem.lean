import VerifiedTalmud.Catalog
/-! 119b:11. If Rava and Rav Ketina apply the same test of trustworthiness to the same population and moment, the two claims cannot both hold. When the claims are evaluated separately, any consistent assignment gives different answers. This isolates the problem without imposing a solution on the question. -/
namespace Talmud.TrustworthyPeopleInJerusalem
open Catalog

def words : List String := ["ואמר", "רבא", "לא", "חרבה", "ירושלים", "אלא", "בשביל", "שפסקו", "ממנה", "אנשי", "אמנה", "שנאמר", "(ירמיהו", "ה,", "א)", "שוטטו", "בחוצות", "ירושלים", "וראו", "נא", "[ודעו", "ובקשו", "ברחובותיה", "אם", "תמצאו", "איש]", "(אם", "יש", "איש)", "עושה", "משפט", "מבקש", "אמונה", "ואסלח", "לה", "איני", "והאמר", "רב", "קטינא", "אפי'", "בשעת", "כשלונה", "של", "ירושלים", "לא", "פסקו", "ממנה", "אנשי", "אמנה", "שנאמר", "(ישעיהו", "ג,", "ו)", "כי", "יתפש", "איש", "באחיו", "בית", "אביו", "(לאמר)", "שמלה", "לכה", "קצין", "תהיה", "לנו", "דברים", "שבני", "אדם", "מתכסין", "בהן", "כשמלה", "ישנן", "בידיך", "והמכשלה", "הזאת", "תחת", "ידך"]

def reports (first second : Bool) := first = false ∧ second = true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-ketina» then decide ((words.drop 37).take 2 = ["רב", "קטינא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ketina» = true ∧
     (words.drop 2).take 9 = ["לא", "חרבה", "ירושלים", "אלא", "בשביל", "שפסקו", "ממנה", "אנשי", "אמנה"] ∧
     (words.drop 39).take 10 = ["אפי'", "בשעת", "כשלונה", "של", "ירושלים", "לא", "פסקו", "ממנה", "אנשי", "אמנה"]) ∧
    (¬ reports a a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> simp [reports]

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ketina» = true ∧
     (words.drop 35).take 4 = ["איני", "והאמר", "רב", "קטינא"] ∧
     (words.drop 44).take 5 = ["לא", "פסקו", "ממנה", "אנשי", "אמנה"]) ∧
    (reports a b → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl⟩
  decide

end Talmud.TrustworthyPeopleInJerusalem
