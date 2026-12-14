import VerifiedTalmud.Catalog
/-! 61b:8–10. The first flag says the owner is an Israelite man; the second that the rite is performed by the owner. Placing hands is the owner’s rite, so gentiles and women are excluded from it. Waving is done by priests, so one might think no distinction applies. The verse makes the waving depend on the owner too, so gentiles and women do not wave. -/
namespace Talmud.WavingByTheOwnersHands
open Catalog

def paragraph8 : List String := ["א\"ר", "יוסי", "מצינו", "שחלק", "הכתוב", "בין", "קרבן", "ישראל", "לקרבן", "עובדי", "כוכבים", "לקרבן", "נשים", "בסמיכה", "יכול", "נחלוק", "בתנופה"]
def paragraph9 : List String := ["לא", "מה", "לי", "חלק", "בסמיכה", "שהסמיכה", "בבעלים"]
def paragraph10 : List String := ["נחלוק", "בתנופה", "שהתנופה", "בכהנים", "אם", "כן", "מה", "תלמוד", "לומר", "בני", "ישראל", "בני", "ישראל", "מניפין", "ואין", "העובדי", "כוכבים", "מניפין", "בני", "ישראל", "מניפין", "ואין", "הנשים", "מניפות"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev ownerIncluded (israeliteMan ownersRite : Bool) : Bool := israeliteMan || !ownersRite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["יוסי", "מצינו", "שחלק"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 12 = ["מצינו", "שחלק", "הכתוב", "בין", "קרבן", "ישראל", "לקרבן", "עובדי", "כוכבים", "לקרבן", "נשים", "בסמיכה"]) ∧
    (ownerIncluded false true = false ∧ ownerIncluded true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 13 = ["בני", "ישראל", "מניפין", "ואין", "העובדי", "כוכבים", "מניפין", "בני", "ישראל", "מניפין", "ואין", "הנשים", "מניפות"]) ∧
    (ownerIncluded false false = true ∧ ownerIncluded false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WavingByTheOwnersHands
