import VerifiedTalmud.Catalog
/-! 78a:1–3. Yohanan introduces the issue in Judah’s account at Yevamot 77b:23. Compare a verse whose main point would be permission with a verse imposing a prohibition. Distinguish a permission inferred incidentally from a permission that motivates writing the verse. The reply identifies prohibition as the main point. -/
namespace Talmud.TheAimOfTheConditionalVerse
open Catalog

def paragraph1 : List String := ["מצרי", "שני", "במאי", "יטהר", "דלמא", "דאי", "עבר", "ונסיב", "דאי", "לא", "כתיב", "קרא"]
def paragraph2 : List String := ["הרי", "ממזר", "דאי", "וכתביה", "קרא", "דאי", "לאיסורא", "כתב", "דאי", "להיתרא", "לא", "כתב"]
def paragraph3 : List String := ["הרי", "מחזיר", "גרושתו", "דאי", "להיתרא", "וכתביה", "התם", "משום", "עיקר", "איסורא", "הוא", "דכתביה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context77bp23 : List String := ["א\"ר", "יוחנן", "אי", "לאו", "דאמר", "ר'", "יהודה", "הכתוב", "תלאן", "בלידה", "לא", "מצא", "ידיו", "ורגליו", "בבית", "המדרש", "כיון", "דאמר", "מר", "קהל", "גרים", "איקרי", "קהל"]
abbrev objection1907 (requiresViolation permits mainPurpose : Bool) := requiresViolation && permits && mainPurpose
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context77bp23.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context77bp23.drop 5).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (v p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["מצרי", "שני", "במאי", "יטהר"] ∧
     (words.drop 17).take 7 = ["דאי", "לאיסורא", "כתב", "דאי", "להיתרא", "לא", "כתב"]) ∧
    (objection1907 v p true = true ↔ v = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

theorem consequence (v p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["הרי", "מחזיר", "גרושתו", "דאי", "להיתרא", "וכתביה"] ∧
     (words.drop 30).take 6 = ["התם", "משום", "עיקר", "איסורא", "הוא", "דכתביה"]) ∧
    (objection1907 v true p ≠ objection1907 v true false ↔ v = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

end Talmud.TheAimOfTheConditionalVerse
