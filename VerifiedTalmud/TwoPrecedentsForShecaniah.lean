import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:6. The first proposal for Shecaniah ben Jehiel invokes Joshua. The collective accusation leaves the individual unnamed. Keep the two suggestions distinct. The text offers Moses as a second possible precedent. -/
namespace Talmud.TwoPrecedentsForShecaniah
open Catalog

def words : List String := ["ושכניה", "בן", "יחיאל", "מהיכא", "גמר", "לה", "מיהושע", "דכתיב", "(יהושע", "ז,", "י)", "ויאמר", "ה'", "אל", "יהושע", "קום", "לך", "למה", "זה", "אתה", "נופל", "על", "פניך", "חטא", "ישראל", "אמר", "לפניו", "רבש\"ע", "מי", "חטא", "אמר", "לו", "וכי", "דילטור", "אני", "לך", "הטל", "גורלות", "ואיבעית", "אימא", "ממשה", "דכתיב", "(שמות", "טז,", "כח)", "עד", "אנה", "מאנתם"]

abbrev precedent (alternative : Bool) := if alternative then «moses» else «joshua»
abbrev instruction (alternative : Bool) := if alternative then "עד אנה מאנתם" else "הטל גורלות"

def inPassage (p : Person) : Bool :=
  if p = «shecaniah-ben-jehiel» then decide ((words.drop 0).take 3 = ["ושכניה", "בן", "יחיאל"]) else
  if p = «joshua» then decide ((words.drop 6).take 1 = ["מיהושע"]) else
  if p = «moses» then decide ((words.drop 40).take 1 = ["ממשה"]) else
  false

theorem textualCase  :
    (inPassage «shecaniah-ben-jehiel» = true ∧
     inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 0).take 7 = ["ושכניה", "בן", "יחיאל", "מהיכא", "גמר", "לה", "מיהושע"] ∧
     (words.drop 36).take 2 = ["הטל", "גורלות"]) ∧
    (precedent false = «joshua» ∧ instruction false = "הטל גורלות") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shecaniah-ben-jehiel» = true ∧
     inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 38).take 3 = ["ואיבעית", "אימא", "ממשה"] ∧
     (words.drop 45).take 3 = ["עד", "אנה", "מאנתם"]) ∧
    (precedent a = «moses» ↔ instruction a = "עד אנה מאנתם") := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoPrecedentsForShecaniah
