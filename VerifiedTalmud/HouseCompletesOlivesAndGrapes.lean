import VerifiedTalmud.Catalog
/-! 88b:6–7. The answer to his objection: bringing the produce into the house is the completion of its work. The flags mark a granary crop, produce brought home, and produce threshed; for olives and grapes bringing home decides. The alternative answer: Rabbi Yannai spoke of olives and grapes, which have no granary; for wheat and barley the granary is written explicitly, so threshing completes them whether or not they were brought home. -/
namespace Talmud.HouseCompletesOlivesAndGrapes
open Catalog

def paragraph6 : List String := ["מתיב", "מר", "זוטרא", "בריה", "דרב", "נחמן", "גורנו", "למעשר", "לחייב", "עליו", "משום", "טבל", "משתגמר", "מלאכתן", "ואיזהו", "גמר", "מלאכתן", "מלאכת", "הכנסתן", "מאי", "לאו", "הכנסתן", "אפילו", "בשדה"]
def paragraph7 : List String := ["לא", "הכנסתן", "לבית", "זה", "הוא", "גמר", "מלאכתן", "ואיבעית", "אימא", "כי", "קאמר", "רבי", "ינאי", "בזיתים", "וענבים", "דלאו", "בני", "גורן", "נינהו", "אבל", "חטין", "ושעורין", "גורן", "בהדיא", "כתיב", "ביה"]

def words : List String := paragraph6 ++ paragraph7
abbrev complete (granaryCrop broughtHome threshed : Bool) : Bool := if granaryCrop then threshed else broughtHome

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 1).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 35).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 25).take 6 = ["הכנסתן", "לבית", "זה", "הוא", "גמר", "מלאכתן"]) ∧
    (complete false true false = true ∧ complete false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 43).take 7 = ["אבל", "חטין", "ושעורין", "גורן", "בהדיא", "כתיב", "ביה"]) ∧
    (complete true h true = true ∧ complete true h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HouseCompletesOlivesAndGrapes
