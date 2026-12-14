import VerifiedTalmud.Catalog
/-! 33b:6–7. The flags mark Rabbi Meir’s view and a spot where the cut causes a blemish. Only that combination forbids it; the Rabbis allow even such a spot. The flags mark Rabbi Shimon’s view and the blemish coming from the bleeding. The Rabbis forbid slaughter for that blemish; Rabbi Shimon allows it. His name and Rabbi Yehuda’s are abbreviated in the Hebrew, so they are not linked. -/
namespace Talmud.BleedingACongestedFirstborn
open Catalog

def paragraph6 : List String := ["גמ׳", "ת\"ר", "בכור", "שאחזו", "דם", "מקיזין", "לו", "את", "הדם", "במקום", "שאין", "עושים", "בו", "מום", "ואין", "מקיזין", "לו", "את", "הדם", "במקום", "שעושין", "בו", "מום", "דברי", "רבי", "מאיר"]
def paragraph7 : List String := ["וחכ\"א", "אף", "במקום", "שעושה", "בו", "מום", "ובלבד", "שלא", "ישחט", "על", "אותו", "המום", "ר\"ש", "אומר", "אף", "נשחט", "על", "אותו", "המום", "ר'", "יהודה", "אומר", "אפי'", "מת", "אין", "מקיזין", "לו", "את", "הדם"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayBleed (followsMeir blemishingSpot : Bool) : Bool := !(followsMeir && blemishingSpot)
abbrev maySlaughterOn (followsShimon fromTheBleeding : Bool) : Bool := followsShimon || !fromTheBleeding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 9 = ["ואין", "מקיזין", "לו", "את", "הדם", "במקום", "שעושין", "בו", "מום"]) ∧
    (mayBleed m b = false ↔ m = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 32).take 6 = ["ובלבד", "שלא", "ישחט", "על", "אותו", "המום"]) ∧
    (maySlaughterOn false true = false ∧ maySlaughterOn true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BleedingACongestedFirstborn
