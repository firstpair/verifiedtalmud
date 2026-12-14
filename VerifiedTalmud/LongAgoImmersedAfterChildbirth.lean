import VerifiedTalmud.Catalog
/-! 71b:17. The first flag selects Beit Shammai’s view; the second says much time has passed since that immersion. Rav Ketina says the dispute concerns one who immersed long ago: Beit Shammai require a new immersion. Beit Hillel let her rely on the first immersion however long ago it was. -/
namespace Talmud.LongAgoImmersedAfterChildbirth
open Catalog

def words : List String := ["בית", "שמאי", "מאי", "בינייהו", "אמר", "רב", "קטינא", "טבול", "יום", "ארוך", "איכא", "בינייהו"]

abbrev reliesOnFirstImmersion (shammaiView longSinceImmersion : Bool) : Bool := !(shammaiView && longSinceImmersion)

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 4).take 3 = ["אמר", "רב", "קטינא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 7).take 5 = ["טבול", "יום", "ארוך", "איכא", "בינייהו"]) ∧
    (reliesOnFirstImmersion true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 0).take 4 = ["בית", "שמאי", "מאי", "בינייהו"]) ∧
    (reliesOnFirstImmersion false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LongAgoImmersedAfterChildbirth
