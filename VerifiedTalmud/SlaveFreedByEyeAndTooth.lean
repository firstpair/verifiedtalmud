import VerifiedTalmud.Catalog
/-! 24b:8. Rabbi Shimon (ר״ש of the baraita, taken as Rabbi Shimon bar Yoḥai) derives “sending” from a wife, who leaves by a document. The flags mark the analogy and the slave being free from the outset. For Rabbi Meir (ר״מ) the verse says “free” first, so the slave is free from the outset and needs no bill whatever the analogy. -/
namespace Talmud.SlaveFreedByEyeAndTooth
open Catalog

def words : List String := ["מ\"ט", "דר\"ש", "יליף", "שילוח", "שילוח", "מאשה", "מה", "אשה", "בשטר", "אף", "עבד", "נמי", "בשטר", "ור\"מ", "אי", "כתב", "חפשי", "לבסוף", "כדקאמרת", "השתא", "דכתב", "לחפשי", "ישלחנו", "הוה", "ליה", "חפשי", "מעיקרא"]

abbrev needsBill (womanAnalogy freeFromStart : Bool) : Bool := womanAnalogy && !freeFromStart
abbrev shimonSage : Person := «shimon-bar-yochai»
abbrev meirSage : Person := «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["דר\"ש"]) else
  if p = «rabbi-meir» then decide ((words.drop 13).take 1 = ["ור\"מ"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["מה", "אשה", "בשטר", "אף", "עבד", "נמי", "בשטר"]) ∧
    (shimonSage = «shimon-bar-yochai» ∧ needsBill true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 4 = ["הוה", "ליה", "חפשי", "מעיקרא"]) ∧
    (meirSage = «rabbi-meir» ∧ needsBill true true = false ∧ needsBill false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveFreedByEyeAndTooth
