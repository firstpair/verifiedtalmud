import VerifiedTalmud.Catalog
/-! 12a:1–2. The first flag marks that he could renounce his property and become poor, the second that he could then take it for himself. Since he could acquire it for himself, he acquires it for his friend. The first flag marks the Rabbis’ view, the second that the verse “you shall not gather for the poor” applies. For them it forbids gathering on the poor man’s behalf. -/
namespace Talmud.PeahGatheredForAPoorFriend
open Catalog

def paragraph1 : List String := ["דלמא", "לא", "היא", "עד", "כאן", "לא", "קאמר", "ר'", "אליעזר", "התם", "אלא", "דמיגו", "דאי", "בעי", "מפקר", "להו", "לנכסיה", "והוי", "עני", "וחזי", "ליה", "ומיגו", "דזכי", "ליה", "לנפשיה", "זכי", "לחבריה", "אבל", "הכא", "לא"]
def paragraph2 : List String := ["ועד", "כאן", "לא", "קאמרי", "רבנן", "התם", "אלא", "דכתיב", "(ויקרא", "כג,", "כב)", "לא", "תלקט", "לעני", "לא", "תלקט", "לו", "לעני", "אבל", "הכא", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquiresForPoor (couldBecomePoor forSelf : Bool) : Bool := couldBecomePoor && forSelf
abbrev gatherForPoor (rabbisView verseForbids : Bool) : Bool := !(rabbisView && verseForbids)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["אליעזר"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 10 = ["דמיגו", "דאי", "בעי", "מפקר", "להו", "לנכסיה", "והוי", "עני", "וחזי", "ליה"]) ∧
    (acquiresForPoor c s = true ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 3 = ["לא", "תלקט", "לעני"]) ∧
    (gatherForPoor true true = false ∧ gatherForPoor false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeahGatheredForAPoorFriend
