import VerifiedTalmud.Catalog
/-! 26a:3–4. One might think that because of the animal’s suffering one may use an artifice and lift it out, as Rabbi Yehoshua allows; the mishna teaches otherwise. The first flag marks the suffering, the second following Rabbi Yehoshua. Even then he may not slaughter it, since an unblemished firstborn may not be slaughtered. -/
namespace Talmud.FirstbornInTheCisternAndRabbiYehoshua
open Catalog

def paragraph3 : List String := ["בכור", "שנפל", "לבור", "אצטריכא", "ליה", "סד\"א", "משום", "צער", "בעלי", "חיים", "לערים", "ולסקיה", "כר'", "יהושע", "קמ\"ל"]
def paragraph4 : List String := ["אי", "הכי", "לא", "ישחוט", "לא", "יעלה", "וישחוט", "מבעי", "ליה", "לא", "צריכא", "דעבר", "ואסקיה", "סד\"א", "לשחטיה", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayLiftByArtifice (animalSuffers followsYehoshua : Bool) : Bool := animalSuffers && followsYehoshua
abbrev mayThenSlaughter (raised unblemished : Bool) : Bool := raised && !unblemished
abbrev view : Person := «rabbi-yehoshua-b-hananyah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 12).take 2 = ["כר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 6 = ["משום", "צער", "בעלי", "חיים", "לערים", "ולסקיה"]) ∧
    (view = «rabbi-yehoshua-b-hananyah» ∧ mayLiftByArtifice true true = true ∧ mayLiftByArtifice true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 2 = ["דעבר", "ואסקיה"]) ∧
    (mayThenSlaughter true true = false ∧ mayThenSlaughter true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornInTheCisternAndRabbiYehoshua
