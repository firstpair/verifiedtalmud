import VerifiedTalmud.Catalog
/-! 124a:2. For appreciation after death, Rabbi includes spontaneous gain in the double share. The opening view excludes postmortem gain. Only the increment is tested. Neither view doubles this improvement. -/
namespace Talmud.TheFirstbornAndImprovementByHeirs
open Catalog

def words : List String := ["מני", "ר'", "היא", "דתניא", "אין", "בכור", "נוטל", "פי", "שנים", "בשבח", "ששבחו", "נכסים", "לאחר", "מיתת", "אביהן", "רבי", "אומר", "אומר", "אני", "בכור", "נוטל", "פי", "שנים", "בשבח", "ששבחו", "נכסים", "לאחר", "מיתת", "אביהן", "אבל", "לא", "בשבח", "שהשביחו", "יתומים", "לאחר", "מיתת", "אביהן"]

abbrev doubleGain (rabbi heirsWorked : Bool) := rabbi && !heirsWorked

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 1 = ["רבי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 6 = ["אין", "בכור", "נוטל", "פי", "שנים", "בשבח"] ∧
     (words.drop 15).take 9 = ["רבי", "אומר", "אומר", "אני", "בכור", "נוטל", "פי", "שנים", "בשבח"]) ∧
    ((doubleGain true h ≠ doubleGain false h) ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 29).take 8 = ["אבל", "לא", "בשבח", "שהשביחו", "יתומים", "לאחר", "מיתת", "אביהן"]) ∧
    (doubleGain r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheFirstbornAndImprovementByHeirs
