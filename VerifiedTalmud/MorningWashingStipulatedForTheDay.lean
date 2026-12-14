import VerifiedTalmud.Catalog
/-! 106b:4. The first flag says he washed in the morning, the second that he stipulated that the washing serve the whole day. Rav says one may wash in the morning and stipulate for the whole day. The Jerusalem Talmud version of Rav’s ruling (Berakhot 8:2) does not mention the stipulation. Rabbi Avina likewise told the townspeople to wash once a day; without the morning washing, or without the stipulation, it does not serve the whole day. -/
namespace Talmud.MorningWashingStipulatedForTheDay
open Catalog

def words : List String := ["אמר", "רב", "נוטל", "אדם", "את", "שתי", "ידיו", "שחרית", "ומתנה", "עליהן", "כל", "היום", "כולו", "אמר", "להו", "רבי", "אבינא", "לבני"]

abbrev servesAllDay (washedInMorning stipulated : Bool) : Bool := washedInMorning && stipulated

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נוטל"]) else
  if p = «rabbi-avina» then decide ((words.drop 15).take 3 = ["רבי", "אבינא", "לבני"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 2).take 11 = ["נוטל", "אדם", "את", "שתי", "ידיו", "שחרית", "ומתנה", "עליהן", "כל", "היום", "כולו"]) ∧
    (servesAllDay true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 13).take 5 = ["אמר", "להו", "רבי", "אבינא", "לבני"]) ∧
    (servesAllDay false s = false ∧ servesAllDay true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MorningWashingStipulatedForTheDay
