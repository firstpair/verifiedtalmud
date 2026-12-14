import VerifiedTalmud.Catalog
/-! 61a:2. The first flag marks few words, the second speech before God; there, words must be few. Only many words before God; the rule says nothing of other speech. -/
namespace Talmud.FewWordsBeforeTheHolyOne
open Catalog

def words : List String := ["ואמר", "רב", "הונא", "אמר", "רב", "משום", "ר'", "מאיר", "לעולם", "יהיו", "דבריו", "של", "אדם", "מועטין", "לפני", "הקב\"ה", "שנאמר", "(קהלת", "ה,", "א)", "אל", "תבהל", "על", "פיך", "ולבך", "אל", "ימהר", "להוציא", "דבר", "לפני", "האלהים", "כי", "האלהים", "בשמים", "ואתה", "על", "הארץ", "על", "כן", "יהיו", "דבריך", "מעטים:"]

abbrev fitting (fewWords beforeGod : Bool) : Bool := !beforeGod || fewWords

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 6 = ["לעולם", "יהיו", "דבריו", "של", "אדם", "מועטין"]) ∧
    (fitting true true = true ∧ fitting false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f g : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 6 = ["כי", "האלהים", "בשמים", "ואתה", "על", "הארץ"]) ∧
    (fitting f g = false ↔ (f = false ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

end Talmud.FewWordsBeforeTheHolyOne
