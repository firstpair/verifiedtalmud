import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 80b:11. The first seven cues include Levi, Yitzhak bar Shmuel bar Marta, Shisha, Ashi and Dimi as checked against 80b–81a. The third cue is left open because the gloss names Ulla bar Abba while 81a reads Rav Ila. The combined cue also mentions Kahana without a number. The second sequence has more written tokens. Some topics span several tokens and the first list itself can combine speakers. -/
namespace Talmud.TheTwoMnemonicSeriesForTheThankOffering
open Catalog

def words : List String := ["סימן", "למודי\"ם", "מיד\"ת", "על\"ה", "שי\"ש", "שכ\"ן", "דדמ\"ה", "דא\"י", "חל\"ש", "מות\"ר", "תמור\"ה", "בחו\"ץ", "חזקי\"ה", "הפרי\"ש", "חטא\"ת", "לאח\"ר", "יות\"ר"]

abbrev cues123 := (words.drop 1).take 7
abbrev topics123 := words.drop 8

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 1).take 1 = ["למודי\"ם"]) else
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 2).take 1 = ["מיד\"ת"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 4).take 1 = ["שי\"ש"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 1 = ["שכ\"ן"]) else
  if p = «rav-dimi-son-of-rav-huna-of-dimhorya» then decide ((words.drop 6).take 1 = ["דדמ\"ה"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-dimi-son-of-rav-huna-of-dimhorya» = true ∧
     (words.drop 0).take 8 = ["סימן", "למודי\"ם", "מיד\"ת", "על\"ה", "שי\"ש", "שכ\"ן", "דדמ\"ה", "דא\"י"]) ∧
    (cues123.length = 7 ∧ cues123.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-dimi-son-of-rav-huna-of-dimhorya» = true ∧
     (words.drop 8).take 9 = ["חל\"ש", "מות\"ר", "תמור\"ה", "בחו\"ץ", "חזקי\"ה", "הפרי\"ש", "חטא\"ת", "לאח\"ר", "יות\"ר"]) ∧
    (topics123.length = cues123.length + 2 ∧ cues123 ++ topics123 = words.tail) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoMnemonicSeriesForTheThankOffering
