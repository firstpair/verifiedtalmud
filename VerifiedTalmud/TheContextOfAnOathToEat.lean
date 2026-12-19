import VerifiedTalmud.Catalog
/-! 16a:4–5. Read each entry as future or past, then affirmative or negative. The four distinct pairs place the contested future wording opposite an explicit negative, while the initial ruling had treated that wording as prohibitive. In Abaye’s proposed resolution adopt the preceding repeated response when the speaker is pressed to eat. Outside the specified exchange retain the ordinary affirmative reading for this comparison. -/
namespace Talmud.TheContextOfAnOathToEat
open Catalog

def paragraph4 : List String := ["מתני׳", "שבועה", "לא", "אוכל", "לך", "הא", "שבועה", "שאוכל", "לך", "לא", "שבועה", "לא", "אוכל", "לך", "אסור:"]
def paragraph5 : List String := ["גמ׳", "מכלל", "דהא", "שבועה", "שאוכל", "לך", "דלא", "אכילנא", "משמע", "ורמינהו", "שבועות", "שתים", "שהן", "ארבע", "שאוכל", "ושלא", "אוכל", "שאכלתי", "ושלא", "אכלתי", "מדקאמר", "שלא", "אוכל", "שאכלתי", "ושלא", "אכלתי", "מכלל", "דשאוכל", "לך", "דאכילנא", "משמע"]

def words : List String := paragraph4 ++ paragraph5
def context16ap6 : List String := ["אמר", "אביי", "שאוכל", "שתי", "לשונות", "משמע", "היו", "מסרבין", "בו", "לאכול", "ואמר", "אכילנא", "אכילנא", "ותו", "שבועה", "שאוכל", "דאכילנא", "משמע", "אבל", "אמר", "לא", "אכילנא", "לא", "אכילנא", "ותו", "אמר", "שבועה", "שאוכל", "דלא", "אכילנא", "קאמר"]
def statements : List (Bool × Bool) :=
  [(true,true), (true,false), (false,true), (false,false)]
def meaning (invited repeatedAcceptance : Bool) :=
  if invited then repeatedAcceptance else true
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context16ap6.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    ((words.drop 5).take 4 = ["הא", "שבועה", "שאוכל", "לך"] ∧
     (words.drop 25).take 4 = ["שבועות", "שתים", "שהן", "ארבע"] ∧
     (words.drop 29).take 6 = ["שאוכל", "ושלא", "אוכל", "שאכלתי", "ושלא", "אכלתי"]) ∧
    (statements.length = 4 ∧ statements.Nodup ∧ statements.take 2 = [(true,true),(true,false)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 3 = ["דלא", "אכילנא", "משמע"] ∧
     (words.drop 41).take 5 = ["מכלל", "דשאוכל", "לך", "דאכילנא", "משמע"]) ∧
    (((context16ap6.drop 2).take 4 = ["שאוכל", "שתי", "לשונות", "משמע"]) ∧ (meaning i a = false ↔ i = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.TheContextOfAnOathToEat
