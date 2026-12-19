import VerifiedTalmud.Catalog
/-! 69a:4. Rav Pappa reads beside the head. Under the rule against bedding of mixed fabric, changing position resolves this particular objection exactly for a mixed belt. Parameterize the fabric directly because the parenthetical wording affects which comparison is intended. The case for an objection needs both the composition and the rule about use beneath the head. -/
namespace Talmud.TheCommonPriestsBelt
open Catalog

def words : List String := ["הניחא", "למ\"ד", "אבנטו", "של", "כהן", "גדול", "(בשאר", "ימות", "השנה)", "זה", "הוא", "אבנטו", "של", "כהן", "הדיוט", "אלא", "למאן", "דאמר", "אבנטו", "של", "כ\"ג", "לא", "זה", "הוא", "אבנטו", "של", "כהן", "הדיוט", "מאי", "איכא", "למימר"]

def context69ap2 : List String := ["פושטין", "ומקפלין", "ומניחין", "אותן", "תחת", "ראשיהן", "שמעת", "מינה", "בגדי", "כהונה", "ניתנו", "ליהנות", "בהן", "אמר", "רב", "פפא", "לא", "תימא", "תחת", "ראשיהן", "אלא", "אימא", "כנגד", "ראשיהן", "אמר", "רב", "משרשיא", "שמעת", "מינה", "תפילין", "מן", "הצד", "שפיר", "דמי"]
def context69ap3 : List String := ["הכי", "נמי", "מסתברא", "דכנגד", "ראשיהן", "דאי", "סלקא", "דעתך", "תחת", "ראשיהן", "ותיפוק", "לי", "משום", "כלאים", "דהא", "איכא", "אבנט", "ונהי", "נמי", "דניתנו", "ליהנות", "בהן", "הא", "מתהני", "מכלאים"]
def context69ap5 : List String := ["וכי", "תימא", "כלאים", "בלבישה", "והעלאה", "הוא", "דאסור", "בהצעה", "שרי", "והתניא", "(ויקרא", "יט,", "יט)", "לא", "יעלה", "עליך", "אבל", "אתה", "מותר", "להציעו", "תחתיך", "אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן", "שמא", "תיכרך", "נימא", "אחת", "על", "בשרו"]
def difficulty (underHead mixed prohibitsSpreading : Bool) := underHead && mixed && prohibitsSpreading
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context69ap2.drop 13).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (mixed : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 15 = ["הניחא", "למ\"ד", "אבנטו", "של", "כהן", "גדול", "(בשאר", "ימות", "השנה)", "זה", "הוא", "אבנטו", "של", "כהן", "הדיוט"]) ∧
    (((context69ap3.drop 10).take 7 = ["ותיפוק", "לי", "משום", "כלאים", "דהא", "איכא", "אבנט"] ∧ (context69ap5.drop 21).take 6 = ["אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן"]) ∧ (difficulty true mixed true ≠ difficulty false mixed true ↔ mixed = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mixed <;> decide

theorem consequence (mixed rule : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 16 = ["אלא", "למאן", "דאמר", "אבנטו", "של", "כ\"ג", "לא", "זה", "הוא", "אבנטו", "של", "כהן", "הדיוט", "מאי", "איכא", "למימר"]) ∧
    (((context69ap3.drop 10).take 7 = ["ותיפוק", "לי", "משום", "כלאים", "דהא", "איכא", "אבנט"] ∧ (context69ap5.drop 21).take 6 = ["אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן"]) ∧ (difficulty true mixed rule = false ↔ mixed = false ∨ rule = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mixed <;> cases rule <;> decide

end Talmud.TheCommonPriestsBelt
