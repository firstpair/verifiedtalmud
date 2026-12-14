import VerifiedTalmud.Catalog
/-! 68b:10–11. Two chicks for the hen that sits on the eggs. The unfertilized eggs serve as the payment. -/
namespace Talmud.HenForTwoChicks
open Catalog

def paragraph10 : List String := ["תנו", "רבנן", "משכרת", "אשה", "לחברתה", "תרנגולת", "בשני", "אפרוחין", "אשה", "שאמרה", "לחברתה", "תרנגולת", "שלי", "וביצים", "שליכי", "ואני", "ואת", "נחלוק", "באפרוחין", "רבי", "יהודה", "מתיר", "רבי", "שמעון", "אוסר"]
def paragraph11 : List String := ["ורבי", "יהודה", "לא", "בעי", "שכר", "עמלו", "ומזונו", "איכא", "ביצים", "מוזרות"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (sharedProfit toilPaid : Bool) := !sharedProfit || toilPaid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["רבי", "יהודה", "מתיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 3 = ["רבי", "שמעון", "אוסר"]) else
  false

theorem textualCase (hen chicks : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 3 = ["תרנגולת", "בשני", "אפרוחין"]) ∧
    (hen = 1 → chicks = 2 → chicks = 2 * hen) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 3 = ["איכא", "ביצים", "מוזרות"]) ∧
    (permitted true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HenForTwoChicks
