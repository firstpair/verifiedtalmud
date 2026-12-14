import VerifiedTalmud.Catalog
/-! 15b:10–11. Rabbi Oshaya: all preceding days, seven counting the seventh; Rabbi Yoḥanan: only that day. Either the sighting voids all or none, so read: it voids neither the preceding days nor its own. The first flag marks the corrected reading, the second a sighting on the seventh. -/
namespace Talmud.ZavSeeingOnTheSeventhDay
open Catalog

def paragraph10 : List String := ["ואף", "רבי", "אושעיא", "סבר", "למפרע", "מדרבנן", "דתניא", "רבי", "אושעיא", "אמר", "(אבל)", "הרואה", "זב", "בשביעי", "שלו", "סותר", "את", "שלפניו", "ואמר", "ליה", "ר'", "יוחנן", "לא", "נסתור", "אלא", "יומו"]
def paragraph11 : List String := ["מה", "נפשך", "אי", "סתר", "כולהו", "סתר", "אי", "לא", "סתר", "לא", "נסתור", "ולא", "יומו", "אלא", "אימא", "לא", "נסתור", "ולא", "יומו"]

def words : List String := paragraph10 ++ paragraph11
abbrev voidedDays (oshayaView : Bool) (day : Nat) : Nat := if oshayaView then day else 1
abbrev voidsOwnDay (correctedReading seenOnSeventh : Bool) := !correctedReading && seenOnSeventh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 7).take 3 = ["רבי", "אושעיא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 3 = ["יוחנן", "לא", "נסתור"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["הרואה", "זב", "בשביעי", "שלו", "סותר", "את", "שלפניו"]) ∧
    (voidedDays true 7 = 7 ∧ voidedDays false 7 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 6 = ["אלא", "אימא", "לא", "נסתור", "ולא", "יומו"]) ∧
    (voidsOwnDay true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ZavSeeingOnTheSeventhDay
