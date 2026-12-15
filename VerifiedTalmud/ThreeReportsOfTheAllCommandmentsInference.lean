import VerifiedTalmud.Catalog
/-! 8a:20. Read the last variant as unattributed following the aligned edition. Preserve the first two as alternatives. Record the passage’s identification of the single prohibition treated as equivalent to the whole. -/
namespace Talmud.ThreeReportsOfTheAllCommandmentsInference
open Catalog

def words : List String := ["דכ\"ע", "מיהת", "כי", "כתיבי", "הני", "קראי", "בעבודת", "כוכבים", "הוא", "דכתיבי", "מאי", "משמע", "אמר", "רבא", "ואי", "תימא", "ר'", "יהושע", "בן", "לוי", "ואמרי", "לה", "כדי", "אמר", "קרא", "(במדבר", "טו,", "כב)", "וכי", "תשגו", "ולא", "תעשו", "את", "כל", "המצות", "האלה", "איזו", "היא", "מצוה", "שהיא", "שקולה", "ככל", "המצות", "הוי", "אומר", "זו", "עבודת", "כוכבים"]

abbrev reports : List (Option Person) := [some «rava», some «rabbi-yehoshua-b-levi», none]
abbrev inferredSubject (_ : Option Person) := "prohibition of idol worship"

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 16).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 12).take 11 = ["אמר", "רבא", "ואי", "תימא", "ר'", "יהושע", "בן", "לוי", "ואמרי", "לה", "כדי"]) ∧
    (reports.length = 3 ∧ reports.filterMap id = [«rava», «rabbi-yehoshua-b-levi»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 28).take 8 = ["וכי", "תשגו", "ולא", "תעשו", "את", "כל", "המצות", "האלה"] ∧
     (words.drop 36).take 12 = ["איזו", "היא", "מצוה", "שהיא", "שקולה", "ככל", "המצות", "הוי", "אומר", "זו", "עבודת", "כוכבים"]) ∧
    ((reports.map inferredSubject).eraseDups = ["prohibition of idol worship"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeReportsOfTheAllCommandmentsInference
