import VerifiedTalmud.Catalog
/-! 9a:22–23. A prohibition by a mitzva of the Sages and a prohibition by sanctity are disputed, yet they are taught. The first flag is that the case is disputed; the second that it belongs to this chapter. Rabbi Akiva and the Rabbis dispute them, and still they are taught, though elsewhere. The first flag is that the case is disputed; the second that it belongs to this chapter. -/
namespace Talmud.AkivaAndTheRabbisOnMitzvaProhibitions
open Catalog

def paragraph22 : List String := ["ולא", "והרי", "איסור", "מצוה", "ואיסור", "קדושה"]
def paragraph23 : List String := ["דפליגי", "רבי", "עקיבא", "ורבנן", "וקתני"]

def words : List String := paragraph22 ++ paragraph23
abbrev listedInMishna (disputed : Bool) (inThisChapter : Bool) : Bool := !disputed || !inThisChapter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 6 = ["ולא", "והרי", "איסור", "מצוה", "ואיסור", "קדושה"]) ∧
    (listedInMishna true true = false ∧ listedInMishna false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 5 = ["דפליגי", "רבי", "עקיבא", "ורבנן", "וקתני"]) ∧
    (listedInMishna true false = true ∧ listedInMishna d true = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AkivaAndTheRabbisOnMitzvaProhibitions
