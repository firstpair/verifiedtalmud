import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57b:14–16. Count the six items and their six scriptural introductions in the omen list. This is a textual count only. The recovery list has one alternative and the relapse list two. Counting introductions keeps the reported variants separate. -/
namespace Talmud.ThreeListsAndTheirAlternativeEndings
open Catalog

def paragraph14 : List String := ["ששה", "דברים", "סימן", "יפה", "לחולה", "אלו", "הן", "עטוש", "זיעה", "שלשול", "קרי", "ושינה", "וחלום", "עטוש", "דכתיב", "(איוב", "מא,", "י)", "עטישותיו", "תהל", "אור", "זיעה", "דכתיב", "(בראשית", "ג,", "יט)", "בזעת", "אפיך", "תאכל", "לחם", "שלשול", "דכתיב", "(ישעיהו", "נא,", "יד)", "מהר", "צועה", "להפתח", "ולא", "ימות", "לשחת", "קרי", "דכתיב", "(ישעיהו", "נג,", "י)", "יראה", "זרע", "יאריך", "ימים", "שינה", "דכתיב", "(איוב", "ג,", "יג)", "ישנתי", "אז", "ינוח", "לי", "חלום", "דכתיב", "(ישעיהו", "לח,", "טז)", "ותחלימני", "והחייני"]
def paragraph15 : List String := ["ששה", "דברים", "מרפאין", "את", "החולה", "מחליו", "ורפואתו", "רפואה", "אלו", "הן", "כרוב", "ותרדין", "וסיסין", "יבשין", "וקיבה", "והרת", "ויותרת", "הכבד", "וי\"א", "אף", "דגים", "קטנים", "ולא", "עוד", "אלא", "שדגים", "קטנים", "מפרין", "ומברין", "כל", "גופו", "של", "אדם"]
def paragraph16 : List String := ["עשרה", "דברים", "מחזירין", "את", "החולה", "לחליו", "וחליו", "קשה", "אלו", "הן", "האוכל", "בשר", "שור", "בשר", "שמן", "בשר", "צלי", "בשר", "צפרים", "וביצה", "צלויה", "ותגלחת", "ושחלים", "והחלב", "והגבינה", "והמרחץ", "וי\"א", "אף", "אגוזים", "וי\"א", "אף", "קשואים"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev alternatives144 (p : List String) := (p.filter (· == "וי\"א")).length
abbrev initial144 := (paragraph14.drop 7).take 6


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph14.drop 15).take 2 = ["(איוב", "מא,"]) else
  if p = «isaiah» then decide ((paragraph14.drop 32).take 2 = ["(ישעיהו", "נא,"]) else
  false

theorem textualCase  :
    (participant «book-of-job» = true ∧
     participant «isaiah» = true) ∧
    (((words.drop 0).take 5 = ["ששה", "דברים", "סימן", "יפה", "לחולה"] ∧
     (words.drop 7).take 6 = ["עטוש", "זיעה", "שלשול", "קרי", "ושינה", "וחלום"]) ∧
    (initial144.length = 6 ∧ (paragraph14.filter (· == "דכתיב")).length = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «book-of-job» = true ∧
     participant «isaiah» = true) ∧
    (((words.drop 66).take 5 = ["ששה", "דברים", "מרפאין", "את", "החולה"] ∧
     (words.drop 84).take 4 = ["וי\"א", "אף", "דגים", "קטנים"] ∧
     (words.drop 99).take 6 = ["עשרה", "דברים", "מחזירין", "את", "החולה", "לחליו"] ∧
     (words.drop 125).take 6 = ["וי\"א", "אף", "אגוזים", "וי\"א", "אף", "קשואים"]) ∧
    (alternatives144 paragraph14 = 0 ∧ alternatives144 paragraph15 = 1 ∧ alternatives144 paragraph16 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeListsAndTheirAlternativeEndings
