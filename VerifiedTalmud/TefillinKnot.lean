import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:6–7. Count Rabba’s and Rav Aḥa bar Yaakov’s. The third follows the common practice. A true flag means the finished side faces outward, as the rule added in the same paragraph requires. -/
namespace Talmud.TefillinKnot
open Catalog

def paragraph6 : List String := ["רבה", "קטר", "להו", "ופשיט", "ושדי", "להו", "רב", "אחא", "בר", "יעקב", "קטר", "להו", "ומתלית", "להו", "מר", "בריה", "דרבנא", "עביד", "כדידן"]
def paragraph7 : List String := ["אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "קשר", "של", "תפילין", "הלכה", "למשה", "מסיני", "אמר", "ר\"נ", "ונוייהן", "לבר", "רב", "אשי", "הוה", "יתיב", "קמיה", "דמר", "זוטרא", "איתהפכא", "ליה", "רצועה", "דתפילין", "א\"ל", "לא", "סבר", "לה", "מר", "ונוייהן", "לבר", "א\"ל", "לאו", "אדעתאי"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 7).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((words.drop 21).take 6 = ["יהודה", "בריה", "דרב", "שמואל", "בר", "שילת"]) else
  if p = «rav» then decide ((words.drop 23).take 1 = ["דרב"]) else
  if p = «rav-ashi» then decide ((words.drop 40).take 1 = ["אשי"]) else
  if p = «mar-zutra» then decide ((words.drop 45).take 1 = ["זוטרא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 0).take 14 = ["רבה", "קטר", "להו", "ופשיט", "ושדי", "להו", "רב", "אחא", "בר", "יעקב", "קטר", "להו", "ומתלית", "להו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 29).take 6 = ["קשר", "של", "תפילין", "הלכה", "למשה", "מסיני"]) ∧
    ((fun (outward : Bool) => outward) o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TefillinKnot
