import VerifiedTalmud.Catalog
/-! 2b:5–7. He seeks a source for lashes given to conspiring witnesses. The flag marks a prohibition that involves an action; the general rule is that only such a prohibition brings lashes. That prohibition involves no action, and such a prohibition does not bring lashes. -/
namespace Talmud.LashesForConspiringWitnesses
open Catalog

def paragraph5 : List String := ["אמר", "עולא", "רמז", "לעדים", "זוממין", "מן", "התורה", "מנין", "רמז", "לעדים", "זוממין", "והא", "כתיב", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "אלא", "רמז", "לעדים", "זוממין", "שלוקין", "מן", "התורה", "מנין", "דכתיב", "(דברים", "כה,", "א)", "והצדיקו", "את", "הצדיק", "והרשיעו", "את", "הרשע", "(דברים", "כה,", "ב)", "והיה", "אם", "בן", "הכות", "הרשע", "משום", "והצדיקו", "את", "הצדיק", "והרשיעו", "את", "הרשע", "והיה", "אם", "בן", "הכות", "הרשע"]
def paragraph6 : List String := ["אלא", "עדים", "שהרשיעו", "את", "הצדיק", "ואתו", "עדים", "אחריני", "והצדיקו", "את", "הצדיק", "דמעיקרא", "ושוינהו", "להני", "רשעים", "והיה", "אם", "בן", "הכות", "הרשע"]
def paragraph7 : List String := ["ותיפוק", "ליה", "(שמות", "כ,", "יב)", "מלא", "תענה", "משום", "דהוי", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev lashes (involvesAction : Bool) := involvesAction

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 21).take 7 = ["רמז", "לעדים", "זוממין", "שלוקין", "מן", "התורה", "מנין"]) ∧
    (lashes true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (a : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 91).take 8 = ["וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]) ∧
    (lashes a = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LashesForConspiringWitnesses
