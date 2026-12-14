import VerifiedTalmud.Catalog
/-! 13b:2–4. The first flag marks a consecrated animal, the second an idolatrous object; “you shall not do so to the Lord” forbids destroying the first. The first flag marks that the Temple stands, the second that the animal is fit to be offered; without the Temple it does not look like blemishing an offering. -/
namespace Talmud.MaimingConsecratedAndIdolatrousAnimals
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "שאני", "התם", "משום", "בזיון", "קדשים", "ונשחטיה", "מישחט", "אתו", "בהו", "לידי", "תקלה"]
def paragraph3 : List String := ["ולישויה", "גיסטרא", "אמר", "אביי", "אמר", "קרא", "(דברים", "יב,", "ג)", "ונתצתם", "את", "מזבחותם", "[וגו']", "לא", "תעשון", "כן", "לה'", "אלהיכם"]
def paragraph4 : List String := ["רבא", "אמר", "מפני", "שנראה", "כמטיל", "מום", "בקדשים", "נראה", "מום", "מעליא", "הוא", "ה\"מ", "בזמן", "שבית", "המקדש", "קיים", "דחזי", "להקרבה", "השתא", "דלא", "חזי", "להקרבה", "לית", "לן", "בה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayDestroy (consecrated idolatrous : Bool) := idolatrous && !consecrated
abbrev looksLikeBlemish (templeStands fitToOffer : Bool) := templeStands && fitToOffer

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "שאני"]) else
  if p = «rava» then decide ((words.drop 31).take 3 = ["רבא", "אמר", "מפני"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["ונתצתם", "את", "מזבחותם"]) ∧
    (mayDestroy true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 7 = ["השתא", "דלא", "חזי", "להקרבה", "לית", "לן", "בה"]) ∧
    (looksLikeBlemish false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MaimingConsecratedAndIdolatrousAnimals
