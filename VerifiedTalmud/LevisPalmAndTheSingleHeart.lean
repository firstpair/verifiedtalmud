import VerifiedTalmud.Catalog
/-! 45b:9. Rabbi Levi carries the same single-heart predicate from the palm to Israel. The second occurrence continues with the object of devotion. The first leads into the comparison marker. -/
namespace Talmud.LevisPalmAndTheSingleHeart
open Catalog

def words : List String := ["ר'", "לוי", "אומר", "כתמר", "מה", "תמר", "זה", "אין", "לו", "אלא", "לב", "אחד", "אף", "ישראל", "אין", "להם", "אלא", "לב", "אחד", "לאביהם", "שבשמים"]

abbrev heart66 (pronoun : String) := (words.drop (words.idxOf pronoun + 1)).take 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 1).take 1 = ["לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 4).take 8 = ["מה", "תמר", "זה", "אין", "לו", "אלא", "לב", "אחד"] ∧
     (words.drop 12).take 7 = ["אף", "ישראל", "אין", "להם", "אלא", "לב", "אחד"]) ∧
    (heart66 "לו" = ["אלא","לב","אחד"] ∧ heart66 "להם" = heart66 "לו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 12).take 9 = ["אף", "ישראל", "אין", "להם", "אלא", "לב", "אחד", "לאביהם", "שבשמים"]) ∧
    ((words.drop (words.idxOf "לו" + 4)).head? = some "אף" ∧ words.drop (words.idxOf "להם" + 4) = ["לאביהם","שבשמים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevisPalmAndTheSingleHeart
