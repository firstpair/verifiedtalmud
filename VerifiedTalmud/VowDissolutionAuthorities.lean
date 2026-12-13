import VerifiedTalmud.Catalog
/-! 74b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.VowDissolutionAuthorities
open Catalog

def words : List String := ["והתניא", "אצל", "חכם", "והתירה", "אצל", "רופא", "וריפא", "אותה", "אינה", "מקודשת", "אמר", "רבא", "לא", "קשיא", "הא", "רבי", "מאיר", "הא", "רבי", "אלעזר", "הא", "ר\"מ", "דאמר", "אדם", "רוצה", "שתתבזה", "אשתו", "בבית", "דין", "הא", "ר\"א", "דאמר", "אין", "אדם", "רוצה", "שתתבזה", "אשתו", "בב\"ד"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["אמר", "רבא"] else
  if p = «rabbi-meir» then atWords ["רבי", "מאיר"] else
  []

theorem premise :
    witness «rava» = [10] ∧
    witness «rabbi-meir» = [15] ∧
    atWords ["אצל", "חכם", "והתירה"] = [1] ∧
    atWords ["הא", "רבי", "מאיר", "הא", "רבי", "אלעזר"] = [14] := by decide

theorem analysis :
    witness «rabbi-meir» = [15] ∧
    atWords ["אדם", "רוצה", "שתתבזה", "אשתו", "בבית", "דין"] = [23] ∧
    atWords ["אין", "אדם", "רוצה", "שתתבזה", "אשתו", "בב\"ד"] = [32] := by decide

end Talmud.VowDissolutionAuthorities
