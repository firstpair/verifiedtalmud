import VerifiedTalmud.Catalog
/-! 20b:22. The flag says whether the matter is the one the community is engaged in. One should engage in what the community is engaged in. -/
namespace Talmud.StudyWhatTheCommunityStudies
open Catalog

def words : List String := ["ונגרוס", "בפרקא", "אחרינא", "אמר", "רב", "אדא", "בר", "אהבה", "בדבר", "שהצבור", "עוסקין", "בו"]

abbrev fitting2386 (communal : Bool) : Bool := communal

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 3).take 5 = ["אמר", "רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 0).take 3 = ["ונגרוס", "בפרקא", "אחרינא"]) ∧
    (fitting2386 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 8).take 4 = ["בדבר", "שהצבור", "עוסקין", "בו"]) ∧
    (fitting2386 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StudyWhatTheCommunityStudies
