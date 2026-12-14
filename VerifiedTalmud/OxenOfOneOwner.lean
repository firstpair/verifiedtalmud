import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:2–7. Rava of Parzika infers a rule for innocuous oxen, and the reply to him sets the clause among forewarned oxen. Rav Aḥa Sava then objects to that reading. The final answer follows Rabbi Akiva, who treats the two as partners in the ox. The flag records that both oxen are still present. -/
namespace Talmud.OxenOfOneOwner
open Catalog

def paragraph2 : List String := ["היו", "שניהם", "של", "איש", "אחד", "שניהם", "חייבים:", "א\"ל", "רבא", "מפרזיקא", "לרב", "אשי", "ש\"מ", "שוורים", "תמים", "שהזיקו", "רצה", "מזה", "גובה", "רצה", "מזה", "גובה"]
def paragraph3 : List String := ["הכא", "במאי", "עסקינן", "במועדין"]
def paragraph4 : List String := ["אי", "במועדין", "אימא", "סיפא", "היה", "אחד", "גדול", "ואחד", "קטן", "הניזק", "אומר", "גדול", "הזיק", "והמזיק", "אומר", "לא", "כי", "אלא", "קטן", "הזיק", "המוציא", "מחבירו", "עליו", "הראיה", "אי", "במועדין", "מאי", "נפקא", "ליה", "מיניה", "סוף", "סוף", "דמי", "תורא", "מעליא", "בעי", "לשלומי"]
def paragraph5 : List String := ["א\"ל", "סיפא", "בתמין", "ורישא", "במועדין"]
def paragraph6 : List String := ["א\"ל", "רב", "אחא", "סבא", "לרב", "אשי", "אי", "במועדין", "חייבים", "חייב", "גברא", "מיבעי", "ליה", "ותו", "מאי", "שניהם"]
def paragraph7 : List String := ["אלא", "לעולם", "בתמין", "ורבי", "עקיבא", "היא", "דאמר", "שותפין", "נינהו", "וטעמא", "דאיתנהו", "לתרוייהו", "דלא", "מצי", "מדחי", "ליה", "אבל", "ליתנהו", "לתרוייהו", "מצי", "אמר", "ליה", "זיל", "אייתי", "ראיה", "דהאי", "תורא", "אזקך", "ואשלם", "לך:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev collectsFromEither (forewarned : Bool) := forewarned
abbrev canDeflect (bothPresent : Bool) := !bothPresent

def inPassage (p : Person) : Bool :=
  if p = «rava-of-parzika» then decide ((words.drop 8).take 2 = ["רבא", "מפרזיקא"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 2 = ["לרב", "אשי"]) else
  if p = «rav-aha-sava» then decide ((words.drop 69).take 3 = ["רב", "אחא", "סבא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 87).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-sava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 6 = ["רצה", "מזה", "גובה", "רצה", "מזה", "גובה"] ∧
     (words.drop 22).take 4 = ["הכא", "במאי", "עסקינן", "במועדין"]) ∧
    (collectsFromEither m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-sava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 94).take 6 = ["דאיתנהו", "לתרוייהו", "דלא", "מצי", "מדחי", "ליה"]) ∧
    (canDeflect b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OxenOfOneOwner
