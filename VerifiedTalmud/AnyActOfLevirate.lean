import VerifiedTalmud.Catalog
/-! 111b:16. The first flag records an act of intercourse, the second its completeness. The objection concerned one unable to establish a name. Abaye answers from the wording of the verse. -/
namespace Talmud.AnyActOfLevirate
open Catalog

def words : List String := ["קרי", "כאן", "(דברים", "כה,", "ז)", "להקים", "לאחיו", "שם", "והאי", "לאו", "בר", "הכי", "הוא", "אמר", "אביי", "אמר", "קרא", "יבמה", "יבא", "עליה", "כל", "דהו"]

abbrev acquires (act _complete : Bool) := act

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 5 = ["יבמה", "יבא", "עליה", "כל", "דהו"]) ∧
    (acquires a true = acquires a false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 8 = ["להקים", "לאחיו", "שם", "והאי", "לאו", "בר", "הכי", "הוא"]) ∧
    (acquires a c = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.AnyActOfLevirate
