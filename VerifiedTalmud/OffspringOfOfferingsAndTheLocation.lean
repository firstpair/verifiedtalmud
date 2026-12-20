import VerifiedTalmud.Catalog
/-! 25a:7. Use the prior baraita of Rabbi Yishmael. Restrict the established rule to offspring of a sin offering, with no added rule for other offspring. Changing location cannot then alter the result. In the teaching invoked by Rava, the proposal adds other offspring only at the chosen place. The continuation rejects that addition. The model compares the scopes and does not prescribe a procedure. -/
namespace Talmud.OffspringOfOfferingsAndTheLocation
open Catalog

def words : List String := ["קתני", "יכול", "יעלם", "לבית", "הבחירה", "וימנע", "מהם", "מים", "ומזון", "בשביל", "שימותו", "ת\"ל", "ועשית", "עולותיך", "אמאי", "הא", "ולד", "חטאת", "הוא", "דגמירין", "בה", "מיתה", "אי", "לאו", "קרא", "ה\"א", "ולד", "חטאת", "בכל", "מקום"]
def context25ap5 : List String := ["לומר", "לך", "כדרך", "שאתה", "נוהג", "בעולה", "נהוג", "בתמורתה", "כדרך", "שאתה", "נוהג", "בשלמים", "נהוג", "בולדיהם", "יכול", "אף", "ולד", "חטאת", "ותמורת", "אשם", "כן", "ת\"ל", "רק", "דברי", "ר'", "ישמעאל"]
def context25ap3 : List String := ["אמר", "רבא", "מפורשין", "לא", "מצית", "אמרת", "כבר", "פסקה", "תנא", "דבי", "ר'", "ישמעאל", "(דברים", "יב,", "כו)", "רק", "קדשיך", "אשר", "יהיו", "לך", "ונדריך", "בולדי", "קדשים", "ובתמורתם", "הכתוב", "מדבר"]
def context25ap4 : List String := ["מה", "תקנתן", "(דברים", "יב,", "כו)", "תשא", "ובאת", "אל", "המקום", "אשר", "יבחר", "ה'", "יכול", "יעלם", "לבית", "הבחירה", "וימנע", "מהם", "מים", "ומזון", "בשביל", "שימותו", "ת\"ל", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם"]
def context25bp1 : List String := ["וולדי", "קדשים", "בבית", "הבחירה", "קמ\"ל", "דלא"]


def deathRule (sinOff temple otherIncluded : Bool) :=
  sinOff || (temple && otherIncluded)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context25ap5.drop 25).take 1 = ["ישמעאל"]) else
  if p = «rava» then decide ((context25ap3.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem received (sinOff place : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 7 = ["הא", "ולד", "חטאת", "הוא", "דגמירין", "בה", "מיתה"]) ∧
    (deathRule sinOff place false = sinOff) := by
  refine ⟨by decide, ?_⟩
  cases sinOff <;> cases place <;> decide

theorem proposal (sinOff t : Bool) :
    (inPassage «rava» = true ∧
     (context25ap4.drop 26).take 4 = ["ועשית", "עולותיך", "הבשר", "והדם"] ∧
     (context25bp1.drop 0).take 6 = ["וולדי", "קדשים", "בבית", "הבחירה", "קמ\"ל", "דלא"] ∧
     (words.drop 1).take 10 = ["יכול", "יעלם", "לבית", "הבחירה", "וימנע", "מהם", "מים", "ומזון", "בשביל", "שימותו"]) ∧
    (deathRule sinOff t true ≠ deathRule sinOff t false ↔ sinOff = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases sinOff <;> cases t <;> decide

end Talmud.OffspringOfOfferingsAndTheLocation
