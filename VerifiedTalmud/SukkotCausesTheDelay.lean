import VerifiedTalmud.Catalog
/-! 4b:10. The first flag marks his view, the second that Sukkot has passed; the number counts the festivals passed. Sukkot need not be named, since the passage speaks of it: so it is Sukkot that causes the violation. Three festivals must pass. -/
namespace Talmud.SukkotCausesTheDelay
open Catalog

def words : List String := ["ורבי", "אלעזר", "ברבי", "שמעון", "מאי", "טעמא", "דתניא", "רבי", "אלעזר", "בר'", "שמעון", "אומר", "לא", "יאמר", "חג", "הסוכות", "שבו", "דיבר", "הכתוב", "למה", "נאמר", "לומר", "שזה", "גורם"]

abbrev violates (byElazar sukkotPassed : Bool) (festivals : Nat) : Bool := if byElazar then sukkotPassed else 3 ≤ festivals

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 0).take 4 = ["ורבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 12).take 7 = ["לא", "יאמר", "חג", "הסוכות", "שבו", "דיבר", "הכתוב"]) ∧
    (violates true true 1 = true ∧ violates true false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 21).take 3 = ["לומר", "שזה", "גורם"]) ∧
    (violates false s n = true ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [violates]

end Talmud.SukkotCausesTheDelay
