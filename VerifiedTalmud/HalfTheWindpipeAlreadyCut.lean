import VerifiedTalmud.Catalog
/-! 40b:5–6. The windpipe of a bird sin offering was already half cut and he added a little, so all the liabilities come at once. Were it not that Rav Huna said one siman suffices, mention of a sin offering would refute him; the flags mark that ruling and the mention. -/
namespace Talmud.HalfTheWindpipeAlreadyCut
open Catalog

def paragraph5 : List String := ["אלא", "אמר", "מר", "זוטרא", "משמיה", "דרב", "פפא", "הכא", "במאי", "עסקינן", "כגון", "שהיה", "חצי", "קנה", "פגום", "והוסיף", "עליו", "כל", "שהוא", "וגמרו", "דכולהו", "בהדי", "הדדי", "קאתיין"]
def paragraph6 : List String := ["אמר", "רב", "פפא", "אי", "לאו", "דאמר", "רב", "הונא", "סימן", "אחד", "לא", "הויא", "חטאת", "תיובתיה", "מאי", "מעשה", "מעשה", "רבה"]

def words : List String := paragraph5 ++ paragraph6
abbrev allAtOnce (birdSinOffering halfCut : Bool) : Bool := birdSinOffering && halfCut
abbrev refuted (oneSimanSuffices sinOfferingNamed : Bool) : Bool := sinOfferingNamed && !oneSimanSuffices

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 2).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["דרב", "פפא"]) else
  if p = «rav-huna» then decide ((words.drop 30).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 10).take 5 = ["כגון", "שהיה", "חצי", "קנה", "פגום"]) ∧
    (allAtOnce true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 27).take 7 = ["אי", "לאו", "דאמר", "רב", "הונא", "סימן", "אחד"]) ∧
    (refuted true s = false ∧ refuted false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HalfTheWindpipeAlreadyCut
