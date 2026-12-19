import VerifiedTalmud.Catalog
/-! 107b:11. Shema and prayer. Bread with salt and water. -/
namespace Talmud.BreadWithSaltAndWater
open Catalog

def words : List String := ["א\"ל", "את", "אמרת", "לי", "מהתם", "ואנא", "אמינא", "לך", "מהכא", "(שמות", "כג,", "כה)", "ועבדתם", "את", "ה'", "אלהיכם", "וברך", "את", "לחמך", "ואת", "מימיך", "ועבדתם", "את", "ה'", "אלהיכם", "זו", "קריאת", "שמע", "ותפלה", "וברך", "את", "לחמך", "ואת", "מימיך", "זו", "פת", "במלח", "וקיתון", "של", "מים", "מכאן", "ואילך", "והסירותי", "מחלה", "מקרבך"]

abbrev meal3632 : String := "bread with salt and a jug of water"

theorem textualCase  :
    ((words.drop 21).take 8 = ["ועבדתם", "את", "ה'", "אלהיכם", "זו", "קריאת", "שמע", "ותפלה"]) ∧
    (meal3632 = "bread with salt and a jug of water") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 11 = ["וברך", "את", "לחמך", "ואת", "מימיך", "זו", "פת", "במלח", "וקיתון", "של", "מים"]) ∧
    (meal3632 = "bread with salt and a jug of water") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadWithSaltAndWater
