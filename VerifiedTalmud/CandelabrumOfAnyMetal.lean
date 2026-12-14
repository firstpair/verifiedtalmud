import VerifiedTalmud.Catalog
/-! 50b:6. The flags mark a generalization, a detail and a second generalization. Together they include only what resembles the detail. The flags mark metal and explicit gold. The detail, gold, is a metal, so any metal is fit; other material is not. -/
namespace Talmud.CandelabrumOfAnyMetal
open Catalog

def words : List String := ["רבי", "דריש", "כללי", "ופרטי", "(שמות", "כה,", "לא)", "ועשית", "מנורת", "כלל", "זהב", "טהור", "פרט", "מקשה", "תעשה", "המנורה", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "של", "מתכת", "אף", "כל", "של", "מתכת"]

abbrev likeDetail (metal explicitGold : Bool) := metal || explicitGold
abbrev ruleApplies (general detail generalAgain : Bool) := general && detail && generalAgain

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["רבי"]) else
  false

theorem textualCase (g d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 9 = ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]) ∧
    (ruleApplies true true true = true ∧ ruleApplies g d false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 32).take 4 = ["אף", "כל", "של", "מתכת"]) ∧
    (likeDetail true g = true ∧ likeDetail false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CandelabrumOfAnyMetal
