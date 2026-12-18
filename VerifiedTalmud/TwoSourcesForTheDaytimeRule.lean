import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:11. Yoḥanan states the restriction. Rav Hamnuna cites Job and Resh Lakish cites Proverbs. No ordinal is supplied for Hamnuna. Distinguish attribution of the rule from the two derivations offered in support. -/
namespace Talmud.TwoSourcesForTheDaytimeRule
open Catalog

def words : List String := ["א\"ר", "יוחנן", "אסור", "לאדם", "שישמש", "מטתו", "ביום", "אמר", "רב", "המנונא", "מאי", "קרא", "שנאמר", "(איוב", "ג,", "ג)", "יאבד", "יום", "אולד", "בו", "והלילה", "אמר", "הורה", "גבר", "לילה", "ניתן", "להריון", "ויום", "לא", "ניתן", "להריון", "ריש", "לקיש", "אמר", "מהכא", "(משלי", "יט,", "טז)", "בוזה", "דרכיו", "ימות"]

inductive Source1265 where
  | job | proverbs
  deriving DecidableEq
open Source1265
abbrev support1265 (first : Bool) := if first then («rav-hamnuna-unspecified-bavli»,job) else («rabbi-shimon-b-lakish»,proverbs)
abbrev teaching1265 (first : Bool) := («rabbi-yochanan-b-napacha»,support1265 first)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((words.drop 8).take 2 = ["רב", "המנונא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 31).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 2 = ["א\"ר", "יוחנן"] ∧
     (words.drop 7).take 9 = ["אמר", "רב", "המנונא", "מאי", "קרא", "שנאמר", "(איוב", "ג,", "ג)"] ∧
     (words.drop 31).take 7 = ["ריש", "לקיש", "אמר", "מהכא", "(משלי", "יט,", "טז)"]) ∧
    (support1265 true = («rav-hamnuna-unspecified-bavli»,job) ∧ support1265 false = («rabbi-shimon-b-lakish»,proverbs)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 7 = ["לילה", "ניתן", "להריון", "ויום", "לא", "ניתן", "להריון"] ∧
     (words.drop 31).take 4 = ["ריש", "לקיש", "אמר", "מהכא"]) ∧
    ((teaching1265 b).1 = «rabbi-yochanan-b-napacha» ∧ (teaching1265 b).2.1 ≠ (teaching1265 (!b)).2.1 ∧ (teaching1265 b).2.2 ≠ (teaching1265 (!b)).2.2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoSourcesForTheDaytimeRule
