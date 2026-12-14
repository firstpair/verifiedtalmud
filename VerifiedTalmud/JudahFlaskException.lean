import VerifiedTalmud.Catalog
/-! 87b:5–6. Use the Mishnah’s initial allocation before the Gemara questions it. Add the oil, change and broken flask as distinct losses. Rabbi Yehuda exempts the shopkeeper. With the vessel excluded, agreement in monetary outcome would require both remaining losses to vanish. -/
namespace Talmud.JudahFlaskException
open Catalog

def paragraph5 : List String := ["מתני׳", "השולח", "את", "בנו", "אצל", "חנווני", "(ופונדיון", "בידו)", "ומדד", "לו", "באיסר", "שמן", "ונתן", "לו", "את", "האיסר", "שבר", "את", "הצלוחית", "ואבד", "את", "האיסר", "חנווני", "חייב", "רבי", "יהודה", "פוטר", "שעל", "מנת", "כן", "שלחו", "ומודים", "חכמים", "לר'", "יהודה", "בזמן", "שהצלוחית", "ביד", "התינוק", "ומדד", "חנווני", "לתוכה", "שחנווני", "פטור:"]
def paragraph6 : List String := ["גמ׳", "בשלמא", "באיסר", "ושמן", "בהא", "פליגי", "דרבנן", "סברי", "לאודועי", "שדריה", "ור'", "יהודה", "סבר", "לשדורי", "ליה", "שדרי'", "אלא", "שבר", "צלוחית", "אבדה", "מדעת", "היא"]

def words : List String := paragraph5 ++ paragraph6
def disputedValue (held : Bool) (oil coin flask : Nat) := oil + coin + if held then 0 else flask

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 1 = ["יהודה"]) else
  false

theorem textualCase (o c f : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 5 = ["חנווני", "חייב", "רבי", "יהודה", "פוטר"] ∧
     (words.drop 35).take 4 = ["בזמן", "שהצלוחית", "ביד", "התינוק"]) ∧
    (disputedValue false o c f - disputedValue true o c f = f) := by
  refine ⟨by decide, ?_⟩
  simp [disputedValue]

theorem consequence (o c f : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 5 = ["בשלמא", "באיסר", "ושמן", "בהא", "פליגי"]) ∧
    (disputedValue true o c f = 0 ↔ o = 0 ∧ c = 0) := by
  refine ⟨by decide, ?_⟩
  simp [disputedValue]

end Talmud.JudahFlaskException
