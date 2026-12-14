import VerifiedTalmud.Catalog
/-! 4a:4–5. The first flag marks a general prohibition; the second marks extra words in the verse that divide it. The Gemara answers that Rabbi Yishmael also does not flog for a general prohibition, but the names of the three animals are superfluous and so divide it. -/
namespace Talmud.OxSheepGoatDivided
open Catalog

def paragraph4 : List String := ["נימא", "בהא", "קמיפלגי", "דר'", "ישמעאל", "סבר", "לוקין", "על", "לאו", "שבכללות", "ורבנן", "סברי", "אין", "לוקין", "על", "לאו", "שבכללות"]
def paragraph5 : List String := ["לעולם", "סבר", "ר'", "ישמעאל", "אין", "לוקין", "על", "לאו", "שבכללות", "ושאני", "הכא", "דמייתרי", "ליה", "קראי", "נכתוב", "קרא", "כל", "חלב", "לא", "תאכלו", "שור", "וכשב", "ועז", "למה", "לי", "ש\"מ", "לחלק"]

def words : List String := paragraph4 ++ paragraph5
abbrev flogged (generalProhibition superfluous : Bool) : Bool := !generalProhibition || superfluous
abbrev lashes (kinds : Nat) (divided : Bool) : Nat := if divided then kinds else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 7 = ["ורבנן", "סברי", "אין", "לוקין", "על", "לאו", "שבכללות"]) ∧
    (flogged true false = false ∧ flogged false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 31).take 11 = ["נכתוב", "קרא", "כל", "חלב", "לא", "תאכלו", "שור", "וכשב", "ועז", "למה", "לי"]) ∧
    (lashes 3 true = 3 ∧ lashes 3 false = 1 ∧ flogged true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxSheepGoatDivided
