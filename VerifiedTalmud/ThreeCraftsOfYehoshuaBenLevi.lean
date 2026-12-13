import VerifiedTalmud.Catalog
/-! 75b:3. Within the three statements Rav Ashi reports from Rabbi Yehoshua ben Levi to Rabbi Ḥiyya bar Abba, the labor classification identifies which craft is meant. The later attribution of the same finishing category to work on glass shows why the uniqueness claim must be restricted to the first three crafts. Adding glass as a fourth case breaks injectivity. -/
namespace Talmud.ThreeCraftsOfYehoshuaBenLevi
open Catalog

def words : List String := ["והממחקו", "והמחתכו:", "אמר", "רבי", "אחא", "בר", "חנינא", "השף", "בין", "העמודים", "בשבת", "חייב", "משום", "ממחק", "אמר", "רבי", "חייא", "בר", "אבא", "ג'", "דברים", "סח", "לי", "רב", "אשי", "משמיה", "דרבי", "יהושע", "בן", "לוי", "המגרר", "ראשי", "כלונסות", "בשבת", "חייב", "משום", "מחתך", "הממרח", "רטיה", "בשבת", "חייב", "משום", "ממחק", "והמסתת", "את", "האבן", "בשבת", "חייב", "משום", "מכה", "בפטיש", "אמר", "ר'", "שמעון", "בן", "קיסמא", "אמר", "רבי", "שמעון", "בן", "לקיש", "הצר", "צורה", "בכלי", "והמנפח", "בכלי", "זכוכית", "חייב", "משום", "מכה", "בפטיש", "א\"ר", "יהודה", "האי", "מאן", "דשקיל", "אקופי", "מגלימי", "חייב", "משום", "מכה", "בפטיש", "והני", "מילי", "דקפיד", "עלייהו:"]

inductive Craft where | trim | spread | dressStone deriving DecidableEq
open Craft
def category : Craft → String
  | trim => "מחתך"
  | spread => "ממחק"
  | dressStone => "מכה בפטיש"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 15).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rav-ashi» then decide ((words.drop 23).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 27).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (x y : Craft) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 19).take 11 = ["ג'", "דברים", "סח", "לי", "רב", "אשי", "משמיה", "דרבי", "יהושע", "בן", "לוי"] ∧
     (words.drop 30).take 7 = ["המגרר", "ראשי", "כלונסות", "בשבת", "חייב", "משום", "מחתך"] ∧
     (words.drop 37).take 6 = ["הממרח", "רטיה", "בשבת", "חייב", "משום", "ממחק"] ∧
     (words.drop 43).take 8 = ["והמסתת", "את", "האבן", "בשבת", "חייב", "משום", "מכה", "בפטיש"]) ∧
    (category x = category y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 43).take 8 = ["והמסתת", "את", "האבן", "בשבת", "חייב", "משום", "מכה", "בפטיש"] ∧
     (words.drop 61).take 10 = ["הצר", "צורה", "בכלי", "והמנפח", "בכלי", "זכוכית", "חייב", "משום", "מכה", "בפטיש"]) ∧
    (∃ x y : Option Craft, x ≠ y ∧ x.elim "מכה בפטיש" category = y.elim "מכה בפטיש" category) := by
  refine ⟨by decide, ?_⟩
  exact ⟨some dressStone, none, by decide⟩

end Talmud.ThreeCraftsOfYehoshuaBenLevi
