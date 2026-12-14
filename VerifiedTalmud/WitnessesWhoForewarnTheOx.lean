import VerifiedTalmud.Catalog
/-! 24b:3–4. The first flag marks witnesses who came one after another, the second witnesses who know the owner but not the ox. Rav Ashi says they came in succession. The flags are as before. Ravina, left unnamed here as the catalog does not separate the Amoraim of that name, says they knew the owner but not the ox. -/
namespace Talmud.WitnessesWhoForewarnTheOx
open Catalog

def paragraph3 : List String := ["דקמרמזי", "רמוזי", "רב", "אשי", "אמר", "כשבאו", "רצופים"]
def paragraph4 : List String := ["רבינא", "אמר", "במכירין", "בעל", "השור", "ואין", "מכירין", "את", "השור"]

def words : List String := paragraph3 ++ paragraph4
abbrev forewarnsOx (cameInSuccession knowOwnerNotOx : Bool) : Bool := cameInSuccession || knowOwnerNotOx

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 4 = ["רב", "אשי", "אמר", "כשבאו"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 5 = ["רב", "אשי", "אמר", "כשבאו", "רצופים"]) ∧
    (forewarnsOx true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 7 = ["במכירין", "בעל", "השור", "ואין", "מכירין", "את", "השור"]) ∧
    (forewarnsOx c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WitnessesWhoForewarnTheOx
