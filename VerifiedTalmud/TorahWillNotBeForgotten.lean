import VerifiedTalmud.Catalog
/-! 138b:17. The verse promises that it shall not be forgotten from his seed. The first flag is that the Torah is forgotten; the second that its rulings are scattered. They will not find a clear ruling in one place, though the Torah is not forgotten. The first flag is that the Torah is forgotten; the second that its rulings are scattered. -/
namespace Talmud.TorahWillNotBeForgotten
open Catalog

def words : List String := ["תניא", "רבי", "שמעון", "בן", "יוחי", "אומר", "חס", "ושלום", "שתשתכח", "תורה", "מישראל", "שנאמר", "(דברים", "לא,", "כא)", "כי", "לא", "תשכח", "מפי", "זרעו", "אלא", "מה", "אני", "מקיים", "ישוטטו", "לבקש", "את", "דבר", "ה'", "ולא", "ימצאו", "שלא", "ימצאו"]

abbrev findsClearRuling (forgotten scattered : Bool) : Bool := !forgotten && !scattered

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["כי", "לא", "תשכח", "מפי", "זרעו"]) ∧
    (findsClearRuling false false = true ∧ findsClearRuling true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 4 = ["ולא", "ימצאו", "שלא", "ימצאו"]) ∧
    (findsClearRuling f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TorahWillNotBeForgotten
