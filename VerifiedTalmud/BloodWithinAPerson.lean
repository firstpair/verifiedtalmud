import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57b:5–6. The flag is true when the word for “in a person” is read with the first clause, as Rabbi Yishmael reads it. The first tanna attaches the word to the end of the verse and derives strangulation. -/
namespace Talmud.BloodWithinAPerson
open Catalog

def paragraph5 : List String := ["משום", "רבי", "ישמעאל", "אמרו", "אף", "על", "העוברין", "מאי", "טעמיה", "דרבי", "ישמעאל", "דכתיב", "(בראשית", "ט,", "ו)", "שופך", "דם", "האדם", "באדם", "דמו", "ישפך", "איזהו", "אדם", "שהוא", "באדם", "הוי", "אומר", "זה", "עובר", "שבמעי", "אמו"]
def paragraph6 : List String := ["ותנא", "קמא", "תנא", "דבי", "מנשה", "הוא", "דאמר", "כל", "מיתה", "האמורה", "לבני", "נח", "אינו", "אלא", "חנק", "ושדי", "ליה", "האי", "באדם", "אסיפיה", "דקרא", "ודרוש", "ביה", "הכי", "באדם", "דמו", "ישפך", "איזהו", "שפיכות", "דמים", "של", "אדם", "שהוא", "בגופו", "של", "אדם", "הוי", "אומר", "זה", "חנק"]

def words : List String := paragraph5 ++ paragraph6
abbrev fetus (joinFirst : Bool) := joinFirst
abbrev strangling (joinFirst : Bool) := !joinFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ישמעאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «school-of-menashe-sanhedrin» then decide ((paragraph6.drop 3).take 2 = ["דבי", "מנשה"]) else
  false

theorem textualCase (p : Bool) :
    (participant «school-of-menashe-sanhedrin» = true) ∧
    ((inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 10 = ["איזהו", "אדם", "שהוא", "באדם", "הוי", "אומר", "זה", "עובר", "שבמעי", "אמו"]) ∧
    (fetus p ≠ strangling p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (participant «school-of-menashe-sanhedrin» = true) ∧
    ((inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 46).take 6 = ["ושדי", "ליה", "האי", "באדם", "אסיפיה", "דקרא"]) ∧
    (strangling p = true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BloodWithinAPerson
