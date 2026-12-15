import VerifiedTalmud.Catalog
/-! 32b:1–2. The first flag marks the Torah duty to prevent animal suffering, the second a monetary loss in unloading. Even Rabbi Shimon would reason a fortiori from suffering, so the duty is by Torah law. Rabbi Shimon is the tanna Rabbi Shimon bar Yoḥai. The a fortiori could rest on the monetary loss in unloading, without animal suffering. -/
namespace Talmud.UnloadingAndAnimalSuffering
open Catalog

def paragraph1 : List String := ["מדברי", "שניהם", "נלמד", "צער", "בעלי", "חיים", "דאורייתא", "ואפי'", "ר\"ש", "לא", "קאמר", "אלא", "משום", "דלא", "מסיימי", "קראי", "אבל", "מסיימי", "קראי", "דרשי'", "ק\"ו", "משום", "מאי", "לאו", "משום", "צער", "בעלי", "חיים", "דרשינן"]
def paragraph2 : List String := ["דלמא", "משום", "דאיכא", "חסרון", "כיס", "וה\"ק", "ומה", "טעינה", "דלית", "בה", "חסרון", "כיס", "חייב", "פריקה", "דאית", "בה", "חסרון", "כיס", "לא", "כ\"ש"]

def words : List String := paragraph1 ++ paragraph2
abbrev unloadDuty (animalSuffering moneyLoss : Bool) : Bool := animalSuffering || moneyLoss

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 3 = ["ר\"ש", "לא", "קאמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 5 = ["נלמד", "צער", "בעלי", "חיים", "דאורייתא"]) ∧
    (unloadDuty true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 5 = ["דלמא", "משום", "דאיכא", "חסרון", "כיס"]) ∧
    (unloadDuty false true = true ∧ unloadDuty false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnloadingAndAnimalSuffering
