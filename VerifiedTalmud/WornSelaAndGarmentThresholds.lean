import VerifiedTalmud.Catalog
/-! 52a:6. Rava assigns the garment teaching to Rabbi Shimon. In a model of loss strictly below a sixth, express the test as a whole number bound when the total divides into six equal parts. Abaye points to the coin’s acceptability. Illustrate with a loss below one sixth that prevents circulation. The model tests only this rationale, leaving the separate statutory coin thresholds open. -/
namespace Talmud.WornSelaAndGarmentThresholds
open Catalog

def words : List String := ["מאי", "שנא", "בסלע", "דפליגי", "ומאי", "שנא", "בטלית", "דלא", "פליגי"]

def context52ap7 : List String := ["אמר", "רבא", "מאן", "תנא", "טלית", "ר\"ש", "היא", "אביי", "אמר", "טלית", "עד", "שתות", "מחיל", "איניש", "דאמרי", "אינשי", "עשיק", "לגביך", "ושוי", "לכרסיך", "סלע", "כיון", "דלא", "סגי", "ליה", "לא", "מחיל"]
def tolerance (coin accepted : Bool) (loss total : Nat) :=
  6*loss < total ∧ (coin = true → accepted = true)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context52ap7.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((context52ap7.drop 5).take 1 = ["ר\"ש"]) else
  if p = «abaye» then decide ((context52ap7.drop 7).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase (loss part : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["מאי", "שנא", "בסלע", "דפליגי", "ומאי", "שנא", "בטלית", "דלא", "פליגי"]) ∧
    (((context52ap7.drop 9).take 5 = ["טלית", "עד", "שתות", "מחיל", "איניש"] ∧ (context52ap7.drop 20).take 7 = ["סלע", "כיון", "דלא", "סגי", "ליה", "לא", "מחיל"]) ∧ (tolerance false false loss (6*part) ↔ loss < part)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [tolerance]

theorem consequence (loss total : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 2 = ["בסלע", "דפליגי"] ∧
     (words.drop 6).take 3 = ["בטלית", "דלא", "פליגי"]) ∧
    (((context52ap7.drop 9).take 5 = ["טלית", "עד", "שתות", "מחיל", "איניש"] ∧ (context52ap7.drop 20).take 7 = ["סלע", "כיון", "דלא", "סגי", "ליה", "לא", "מחיל"]) ∧ (6*loss < total → tolerance false false loss total ∧ ¬ tolerance true false loss total)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [tolerance]

end Talmud.WornSelaAndGarmentThresholds
