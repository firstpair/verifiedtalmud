import VerifiedTalmud.Catalog
/-! 12b:6–7. Rav Ḥisda’s daughter answers that she wants both Rava and Rami bar Ḥama. Rava then asks to be the last. Use the two counts stated. -/
namespace Talmud.ChildProphecyAndTwoHearts
open Catalog

def paragraph6 : List String := ["תנוקת", "מאי", "היא", "כי", "הא", "דבת", "רב", "חסדא", "הוה", "יתבה", "בכנפיה", "דאבוה", "הוו", "יתבי", "קמיה", "רבא", "ורמי", "בר", "חמא", "אמר", "לה", "מאן", "מינייהו", "בעית", "אמרה", "ליה", "תרוייהו", "אמר", "רבא", "ואנא", "בתרא"]
def paragraph7 : List String := ["א\"ר", "אבדימי", "דמן", "חיפה", "קודם", "שיאכל", "אדם", "וישתה", "יש", "לו", "שתי", "לבבות", "לאחר", "שאוכל", "ושותה", "אין", "לו", "אלא", "לב", "אחד", "שנאמר", "(איוב", "יא,", "יב)", "איש", "נבוב", "ילבב", "וכתיב", "(שמות", "כז,", "ח)", "נבוב", "לוחות", "ומתרגמינן", "חליל", "לוחין"]

def words : List String := paragraph6 ++ paragraph7
abbrev hearts (hasEaten : Bool) : Nat := if hasEaten then 1 else 2
abbrev later (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["רב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  if p = «rami-b-hama» then decide ((words.drop 16).take 3 = ["ורמי", "בר", "חמא"]) else
  if p = «rebbi-eudaimon-from-haifa» then decide ((words.drop 32).take 3 = ["אבדימי", "דמן", "חיפה"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rebbi-eudaimon-from-haifa» = true ∧
     (words.drop 27).take 4 = ["אמר", "רבא", "ואנא", "בתרא"]) ∧
    (later «rava» = true ∧ later «rami-b-hama» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rebbi-eudaimon-from-haifa» = true ∧
     (words.drop 35).take 16 = ["קודם", "שיאכל", "אדם", "וישתה", "יש", "לו", "שתי", "לבבות", "לאחר", "שאוכל", "ושותה", "אין", "לו", "אלא", "לב", "אחד"]) ∧
    (b = hearts false → a = hearts true → b - a = 1) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1 h2
  decide

end Talmud.ChildProphecyAndTwoHearts
