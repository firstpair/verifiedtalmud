import VerifiedTalmud.Catalog
/-! 53a:5–7. The first flag marks death by the fumes, the second by the impact; on his own property both belong to the pit’s owner, so he is liable whichever caused it. The first flag marks that the animal began to fall forward, the second that it then turned onto its back; then the fumes that harmed it also killed it, and the owner is liable. -/
namespace Talmud.RavConcedesOnHisOwnPit
open Catalog

def paragraph5 : List String := ["איתיביה", "בבור", "בין", "לפניו", "בין", "לאחריו", "חייב", "תיובתא", "דרב"]
def paragraph6 : List String := ["אמר", "רב", "חסדא", "מודה", "רב", "בבור", "ברשותו", "דחייב", "משום", "דאמר", "ליה", "ממה", "נפשך", "אי", "בהבלא", "מית", "הבלא", "דידך", "הוא", "אי", "בחבטא", "מית", "חבטא", "דידך", "הוא"]
def paragraph7 : List String := ["רבה", "אמר", "הכא", "במאי", "עסקינן", "במתהפך", "דנפל", "אאפיה", "ואתהפיך", "ונפל", "אגביה", "דהבלא", "דאהני", "ביה", "אהני", "ביה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableOwnPit (fumes impact : Bool) := fumes || impact
abbrev liableTumbling (fellForward thenOnBack : Bool) := fellForward && thenOnBack

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["תיובתא", "דרב"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 34).take 2 = ["רבה", "אמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 22).take 6 = ["אי", "בהבלא", "מית", "הבלא", "דידך", "הוא"]) ∧
    (liableOwnPit f (!f) = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 39).take 6 = ["במתהפך", "דנפל", "אאפיה", "ואתהפיך", "ונפל", "אגביה"]) ∧
    (liableTumbling true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavConcedesOnHisOwnPit
