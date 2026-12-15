import VerifiedTalmud.Catalog
/-! 52b:26. The abbreviation denotes Beit Hillel in the discussion of the order of blessings. Keep the final attribution attached to the report. The aligned interpretation places the spices first. -/
namespace Talmud.CustomAccordingToRabbiYehuda
open Catalog

def words : List String := ["וא\"ר", "יוחנן", "נהגו", "העם", "כב\"ה", "אליבא", "דרבי", "יהודה:"]

abbrev practice := (words.drop 2).take 3
abbrev qualifier := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["וא\"ר", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["דרבי", "יהודה:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["וא\"ר", "יוחנן", "נהגו", "העם", "כב\"ה"]) ∧
    (practice = ["נהגו","העם","כב\"ה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["אליבא", "דרבי", "יהודה:"]) ∧
    (qualifier = ["אליבא","דרבי","יהודה:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CustomAccordingToRabbiYehuda
