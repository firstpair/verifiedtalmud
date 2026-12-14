import VerifiedTalmud.Catalog
/-! 102b:19. The verse gives twelve years at his accession and fifty-five years of reign. The first flag marks one who acted like Ahab, the second that the verse compares him with Ahab. The comparison carries Ahab’s loss of a share over to Manasseh. -/
namespace Talmud.ManassehReignedFiftyFive
open Catalog

def words : List String := ["מנשה", "שנשה", "יה", "ד\"א", "מנשה", "שהנשי", "את", "ישראל", "לאביהם", "שבשמים", "ומנלן", "דלא", "אתי", "לעלמא", "דאתי", "דכתיב", "(דברי", "הימים", "ב", "לג,", "א)", "בן", "שתים", "עשרה", "שנה", "מנשה", "במלכו", "וחמשים", "וחמש", "שנה", "מלך", "בירושלים", "(מלכים", "ב", "כא,", "ג)", "ויעש", "(הרע)", "[אשרה]", "(בעיני", "ה')", "כאשר", "עשה", "אחאב", "מלך", "ישראל", "מה", "אחאב", "אין", "לו", "חלק", "לעוה\"ב", "אף", "מנשה", "אין", "לו", "חלק", "לעוה\"ב:"]

abbrev ageAtAccession : Nat := 12
abbrev reignYears : Nat := 55
abbrev hasShare (likeAhab compared : Bool) := !(likeAhab && compared)

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 25).take 2 = ["מנשה", "במלכו"]) else
  if p = «ahab» then decide ((words.drop 42).take 4 = ["עשה", "אחאב", "מלך", "ישראל"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «ahab» = true ∧
     (words.drop 21).take 11 = ["בן", "שתים", "עשרה", "שנה", "מנשה", "במלכו", "וחמשים", "וחמש", "שנה", "מלך", "בירושלים"]) ∧
    (a = ageAtAccession + reignYears → a = 67) := by
  refine ⟨by decide, ?_⟩
  unfold ageAtAccession reignYears
  omega

theorem consequence (l c : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «ahab» = true ∧
     (words.drop 46).take 5 = ["מה", "אחאב", "אין", "לו", "חלק"]) ∧
    (hasShare true true = false ∧ (hasShare l c = true ↔ (l = false ∨ c = false))) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

end Talmud.ManassehReignedFiftyFive
