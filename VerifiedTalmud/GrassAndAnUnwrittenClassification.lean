import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60a:13. Ravina asks about the legal reach of Rabbi Ḥanina bar Pappa’s account. Compare the express words about trees with the reported approval of separate kinds of grass. Only approved conduct lacking express words can distinguish the two positions. The reported conduct is fixed. Holding that approval equivalent to writing decides whether the stated case is included. The competing tests remain consistent about the explicitly named class. The text leaves the choice open. -/
namespace Talmud.GrassAndAnUnwrittenClassification
open Catalog

def words : List String := ["בעי", "רבינא", "הרכיב", "שני", "דשאים", "זה", "על", "גב", "זה"]
def context60ap10 : List String := ["דרש", "רבי", "חנינא", "בר", "פפא", "(תהלים", "קד,", "לא)", "יהי", "כבוד", "ה'", "לעולם", "ישמח", "ה'", "במעשיו", "פסוק", "זה", "שר", "העולם", "אמרו", "בשעה", "שאמר", "הקב\"ה", "(בראשית", "א,", "יב)", "למינהו", "באילנות", "נשאו", "דשאים", "קל", "וחומר", "בעצמן"]
def context60ap11 : List String := ["אם", "רצונו", "של", "הקב\"ה", "בערבוביא", "למה", "אמר", "למינהו", "באילנות", "ועוד", "ק\"ו", "ומה", "אילנות", "שאין", "דרכן", "לצאת", "בערבוביא", "אמר", "הקב\"ה", "למינהו", "אנו", "עאכ\"ו"]
def context60ap12 : List String := ["מיד", "כל", "אחד", "ואחד", "יצא", "למינו", "פתח", "שר", "העולם", "ואמר", "יהי", "כבוד", "ה'", "לעולם", "ישמח", "ה'", "במעשיו"]
def context60bp1 : List String := ["לר'", "חנינא", "בר", "פפא", "מהו", "כיון", "דלא", "כתב", "בהו", "למינהו", "לא", "מיחייב", "או", "דילמא", "כיון", "דהסכים", "אידיהו", "כמאן", "דכתיב", "בהו", "למינהו", "דמיא", "תיקו:"]


def binding (written endorsed treatAsWritten : Bool) := written || (endorsed && treatAsWritten)

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((context60ap10.drop 2).take 3 = ["חנינא", "בר", "פפא"]) else
  false

theorem extension (written endorsed : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (context60ap11.drop 5).take 4 = ["למה", "אמר", "למינהו", "באילנות"] ∧
     (context60ap12.drop 0).take 6 = ["מיד", "כל", "אחד", "ואחד", "יצא", "למינו"] ∧
     (words.drop 0).take 9 = ["בעי", "רבינא", "הרכיב", "שני", "דשאים", "זה", "על", "גב", "זה"]) ∧
    (binding written endorsed true ≠ binding written endorsed false ↔ written = false ∧ endorsed = true) := by
  refine ⟨by decide, ?_⟩
  cases written <;> cases endorsed <;> decide

theorem openCase (policy : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (context60bp1.drop 14).take 9 = ["כיון", "דהסכים", "אידיהו", "כמאן", "דכתיב", "בהו", "למינהו", "דמיא", "תיקו:"] ∧
     (words.drop 2).take 3 = ["הרכיב", "שני", "דשאים"]) ∧
    (binding false true policy = policy ∧ binding true true policy = true) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> decide

end Talmud.GrassAndAnUnwrittenClassification
