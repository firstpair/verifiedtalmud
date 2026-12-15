import VerifiedTalmud.Catalog
/-! 2b:1. The name marks the book citation. Take the noun from the cited assembly clause. Model only mutual interference among the nations, the concern of the answer. -/
namespace Talmud.HearingTheKingdomsSeparately
open Catalog

def words : List String := ["וסופריה", "שנאמר", "(ישעיהו", "מג,", "ט)", "ויאספו", "לאומים", "ואין", "לאום", "אלא", "מלכות", "שנאמר", "(בראשית", "כה,", "כג)", "ולאום", "מלאום", "יאמץ", "ומי", "איכא", "ערבוביא", "קמי", "הקב\"ה", "אלא", "כי", "היכי", "דלא", "ליערבבו", "אינהו", "[בהדי", "הדדי]", "דלישמעו", "מאי", "דאמר", "להו"]

abbrev noun := (words.drop 6).take 1
abbrev assemblySource := «isaiah»
abbrev interference (together overlap : Bool) := together && overlap

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 2).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 1).take 6 = ["שנאמר", "(ישעיהו", "מג,", "ט)", "ויאספו", "לאומים"] ∧
     (words.drop 7).take 4 = ["ואין", "לאום", "אלא", "מלכות"]) ∧
    (assemblySource = «isaiah» ∧ noun = ["לאומים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 26).take 9 = ["דלא", "ליערבבו", "אינהו", "[בהדי", "הדדי]", "דלישמעו", "מאי", "דאמר", "להו"]) ∧
    (interference true o ≠ interference false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HearingTheKingdomsSeparately
