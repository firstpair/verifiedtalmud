import VerifiedTalmud.Catalog
/-! 98a:9. In the teaching attributed to Rabbi Akiva, impose daytime independently from the verse cited here. The remaining comparison supplies the other two requirements in this model. Keep Rav Ḥisda’s derivation from Aaron’s own offering as a separate condition. Removing it changes the conjunction precisely when funding fails and both other tests pass. -/
namespace Talmud.DaytimeFromAnotherVerse
open Catalog

def words : List String := ["ביום", "(ויקרא", "ז,", "לח)", "מביום", "צוותו", "נפקא", "כדי", "נסבה"]
def context98ap6 : List String := ["במתניתא", "תנא", "משמיה", "דר\"ע", "מנחה", "מה", "מנחה", "מתקדשת", "בבלוע", "אף", "כל", "מתקדשת", "בבלוע"]
def context98ap8 : List String := ["חטאת", "מה", "חטאת", "אינה", "באה", "אלא", "מן", "החולין", "וביום", "ובידו", "הימנית", "אף", "כל", "אינה", "באה", "אלא", "מן", "החולין", "וביום", "ובידו", "הימנית", "וחטאת", "מנלן", "אמר", "רב", "חסדא", "אמר", "קרא", "(ויקרא", "טז,", "ו)", "והקריב", "אהרן", "את", "פר", "החטאת", "אשר", "לו", "משלו", "ולא", "משל", "ציבור", "ולא", "משל", "מעשר"]


def conditions (own day right : Bool) := own && day && right
def fromComparison (own right : Bool) := own && right

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context98ap6.drop 2).take 2 = ["משמיה", "דר\"ע"]) else
  if p = «rav-chisda» then decide ((context98ap8.drop 23).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «aaron» then decide ((context98ap8.drop 31).take 2 = ["והקריב", "אהרן"]) else
  false

theorem redundantDay (d o r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context98ap8.drop 6).take 5 = ["מן", "החולין", "וביום", "ובידו", "הימנית"] ∧
     (words.drop 4).take 5 = ["מביום", "צוותו", "נפקא", "כדי", "נסבה"]) ∧
    ((d && conditions o d r) = (d && fromComparison o r)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> cases r <;> decide

theorem separateGround (o d r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «aaron» = true ∧
     (context98ap8.drop 6).take 5 = ["מן", "החולין", "וביום", "ובידו", "הימנית"] ∧
     (words.drop 0).take 1 = ["ביום"] ∧
     (words.drop 4).take 3 = ["מביום", "צוותו", "נפקא"]) ∧
    (conditions o d r ≠ (d && r) ↔ o = false ∧ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> cases r <;> decide

end Talmud.DaytimeFromAnotherVerse
