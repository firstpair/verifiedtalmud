import VerifiedTalmud.Catalog
/-! 6b:28. The flag says the year is intercalated. The second letter indicates a second reading, in the second Adar as well, as Rabban Shimon ben Gamliel holds. The function gives who derives the reason from the verse: Rabbi Elazar, taken as the Amora rabbi-elazar-b-pedat (this identification is assumed). -/
namespace Talmud.RabbiElazarOnTheSecondLetterOfPurim
open Catalog

def words : List String := ["רבי", "אלעזר", "אמר", "טעמא", "דר'", "שמעון", "ב\"ג", "מהכא", "דכתיב", "לקיים", "את", "אגרת", "הפורים", "הזאת", "השנית"]

abbrev readings (leapYear : Bool) : Nat := if leapYear then 2 else 1
abbrev explains (secondLetter : Bool) : Option Person := if secondLetter then some «rabbi-elazar-b-pedat» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 6 = ["לקיים", "את", "אגרת", "הפורים", "הזאת", "השנית"]) ∧
    (readings true = 2 ∧ readings false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 4 = ["רבי", "אלעזר", "אמר", "טעמא"]) ∧
    (explains true = some «rabbi-elazar-b-pedat» ∧ explains false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiElazarOnTheSecondLetterOfPurim
