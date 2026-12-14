import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87a:9–11. The young men of Israel who have not tasted sin. The first flag records them, the second the maidens who keep themselves for their husbands. The verse credits both groups as though the Temple were built in their days; the praise needs both, so it fails without the maidens’ modesty. -/
namespace Talmud.YouthsAsTheTemple
open Catalog

def paragraph9 : List String := ["אמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "מאי", "דכתיב", "(תהלים", "קמד,", "יב)", "אשר", "בנינו", "כנטיעים", "מגודלים", "בנעוריהם", "בנותינו", "כזויות", "מחוטבות", "תבנית", "היכל"]
def paragraph10 : List String := ["אשר", "בנינו", "כנטיעים", "אלו", "בחורי", "ישראל", "שלא", "טעמו", "טעם", "חטא", "בנותינו", "כזויות", "אלו", "בתולות", "ישראל", "שאוגדות", "פתחיהן", "לבעליהן", "וכן", "הוא", "אומר", "(זכריה", "ט,", "טו)", "ומלאו", "כמזרק", "כזויות", "מזבח", "איבעית", "אימא", "מהכא", "(תהלים", "קמד,", "יג)", "מזוינו", "מלאים", "מפיקים", "מזן", "אל", "זן"]
def paragraph11 : List String := ["מחוטבות", "תבנית", "היכל", "אלו", "ואלו", "מעלה", "עליהן", "הכתוב", "כאילו", "נבנה", "היכל", "בימיהן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev asTemple (youthsSinless maidensFaithful : Bool) : Bool := youthsSinless && maidensFaithful

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 0).take 5 = ["אמר", "רב", "זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["טוביה", "אמר", "רב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 7 = ["אלו", "בחורי", "ישראל", "שלא", "טעמו", "טעם", "חטא"]) ∧
    (asTemple true true = true ∧ asTemple false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 65).take 9 = ["אלו", "ואלו", "מעלה", "עליהן", "הכתוב", "כאילו", "נבנה", "היכל", "בימיהן"]) ∧
    (asTemple y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.YouthsAsTheTemple
