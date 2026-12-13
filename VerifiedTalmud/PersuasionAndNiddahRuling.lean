import VerifiedTalmud.Catalog
/-! 68b:21. Rabbi Yose and Rabbi Shimon rank Rabbi Akiva above Rabbi Eliezer and Rabbi Eliezer above Rabbi Yehoshua. The reported ruling follows the middle position. In the encoding of the three opinions, Rabbi Akiva alone ranks above the authority followed in practice. -/
namespace Talmud.PersuasionAndNiddahRuling
open Catalog

def words : List String := ["תני", "ר'", "יוסי", "ור'", "שמעון", "אמרי", "נראין", "דברי", "רבי", "אליעזר", "מדברי", "רבי", "יהושע", "ודברי", "רבי", "עקיבא", "מדברי", "כולן", "אבל", "הלכה", "כרבי", "אליעזר"]

def weight (p : Person) := if p = «rabbi-akiva» then 3 else if p = «rabbi-eliezer-b-hyrcanus» then 2 else if p = «rabbi-yehoshua-b-hananyah» then 1 else 0
def followed (p : Person) := p = «rabbi-eliezer-b-hyrcanus»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 1 = ["יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["שמעון"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 11).take 2 = ["רבי", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 12 = ["נראין", "דברי", "רבי", "אליעזר", "מדברי", "רבי", "יהושע", "ודברי", "רבי", "עקיבא", "מדברי", "כולן"] ∧
     (words.drop 18).take 4 = ["אבל", "הלכה", "כרבי", "אליעזר"]) ∧
    (weight «rabbi-yehoshua-b-hananyah» < weight «rabbi-eliezer-b-hyrcanus» ∧ weight «rabbi-eliezer-b-hyrcanus» < weight «rabbi-akiva» ∧ followed «rabbi-eliezer-b-hyrcanus» ∧ ¬ followed «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  unfold followed
  decide

theorem consequence (p : Person) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 9 = ["ודברי", "רבי", "עקיבא", "מדברי", "כולן", "אבל", "הלכה", "כרבי", "אליעזר"]) ∧
    (weight p > weight «rabbi-eliezer-b-hyrcanus» ↔ p = «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «rabbi-akiva»
  · subst p; decide
  · have e : weight «rabbi-eliezer-b-hyrcanus» = 2 := by decide
    rw [e]
    unfold weight
    simp [h]
    split <;> first | decide | split <;> decide

end Talmud.PersuasionAndNiddahRuling
