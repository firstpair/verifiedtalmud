import VerifiedTalmud.Catalog
/-! 59b:2. Rabbi Yosei deems her pure, since the blood may be the man’s. The first flag is Rabbi Shimon’s view; the second that a man also used the basin. Rabbi Yosei and Rabbi Shimon of the Mishna are taken to be Rabbi Yose ben Ḥalafta and Rabbi Shimon bar Yoḥai. A man does not usually emit blood, so blood is presumed to be the woman’s. -/
namespace Talmud.BloodInTheSharedBasin
open Catalog

def words : List String := ["איש", "ואשה", "שעשו", "צרכיהן", "לתוך", "הספל", "ונמצא", "דם", "על", "המים", "רבי", "יוסי", "מטהר", "ורבי", "שמעון", "מטמא", "שאין", "דרך", "האיש", "להוציא", "דם", "אלא", "שחזקת", "דמים", "מן", "האשה"]

abbrev impure (shimonView manAlsoUrinated : Bool) := !manAlsoUrinated || shimonView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 3 = ["רבי", "יוסי", "מטהר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 3 = ["ורבי", "שמעון", "מטמא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 13 = ["איש", "ואשה", "שעשו", "צרכיהן", "לתוך", "הספל", "ונמצא", "דם", "על", "המים", "רבי", "יוסי", "מטהר"]) ∧
    (impure false true = false ∧ impure s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 13 = ["ורבי", "שמעון", "מטמא", "שאין", "דרך", "האיש", "להוציא", "דם", "אלא", "שחזקת", "דמים", "מן", "האשה"]) ∧
    (impure true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BloodInTheSharedBasin
