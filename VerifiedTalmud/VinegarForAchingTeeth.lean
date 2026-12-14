import VerifiedTalmud.Catalog
/-! 111a:3–4. The flags mark sipping it as a remedy and dipping food in it as usual. A true flag marks a wound. Rav Aḥa the Tall, who is Rav Aḥa bar Pappa, is linked to the catalog entry spelled Rabbi Aḥa bar Pappa. -/
namespace Talmud.VinegarForAchingTeeth
open Catalog

def paragraph3 : List String := ["מתני׳", "החושש", "בשיניו", "לא", "יגמע", "בהן", "את", "החומץ", "אבל", "מטבל", "הוא", "כדרכו", "ואם", "נתרפא", "נתרפא", "החושש", "במתניו", "לא", "יסוך", "יין", "וחומץ", "אבל", "סך", "הוא", "את", "השמן", "ולא", "שמן", "וורד", "בני", "מלכים", "סכין", "שמן", "ורד", "על", "מכותיהן", "שכן", "דרכן", "לסוך", "בחול", "ר\"ש", "אומר", "כל", "ישראל", "בני", "מלכים", "הם:"]
def paragraph4 : List String := ["גמ׳", "רמי", "ליה", "רב", "אחא", "אריכא", "דהוא", "רב", "אחא", "בר", "פפא", "לר'", "אבהו", "תנן", "החושש", "בשיניו", "לא", "יגמע", "בהן", "את", "החומץ", "למימרא", "דחומץ", "מעלי", "לשינים", "והכתיב", "(משלי", "י,", "כו)", "כחומץ", "לשינים", "וכעשן", "לעינים", "לא", "קשיא", "הא", "בקיוהא", "דפרי", "הא", "בחלא", "ואיבעית", "אימא", "הא", "והא", "בחלא", "הא", "דאיכא", "מכה", "הא", "דליכא", "מכה", "איכא", "מכה", "מסי", "ליכא", "מכה", "מרפי:"]

def words : List String := paragraph3 ++ paragraph4
abbrev vinegarAllowed (sipping dipping : Bool) := dipping && !sipping
abbrev harms (wound : Bool) := !wound

def inPassage (p : Person) : Bool :=
  if p = «rebbi-ahai-b-pappaios» then decide ((words.drop 54).take 4 = ["רב", "אחא", "בר", "פפא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 59).take 1 = ["אבהו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-ahai-b-pappaios» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 1).take 11 = ["החושש", "בשיניו", "לא", "יגמע", "בהן", "את", "החומץ", "אבל", "מטבל", "הוא", "כדרכו"]) ∧
    (vinegarAllowed false true = true ∧ vinegarAllowed true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «rebbi-ahai-b-pappaios» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 98).take 6 = ["איכא", "מכה", "מסי", "ליכא", "מכה", "מרפי:"]) ∧
    (harms w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.VinegarForAchingTeeth
