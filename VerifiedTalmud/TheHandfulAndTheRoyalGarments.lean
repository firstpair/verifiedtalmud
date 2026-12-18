import VerifiedTalmud.Catalog
/-! 16a:7–8. The preceding scene in 16a:6 and aligned dialogue identify the speakers. Haman contrasts his pledge with the handful. Model Mordecai’s retort as a challenge to independent ownership under the servant premise, without pricing the flour. For the royal garments Mordecai asks for a bath and haircut. Test only his two stated prerequisites. -/
namespace Talmud.TheHandfulAndTheRoyalGarments
open Catalog

def paragraph7 : List String := ["אמר", "להו", "במאי", "עסקיתו", "אמרו", "ליה", "בזמן", "שבית", "המקדש", "קיים", "מאן", "דמנדב", "מנחה", "מייתי", "מלי", "קומציה", "דסולתא", "ומתכפר", "ליה", "אמר", "להו", "אתא", "מלי", "קומצי", "קמחא", "דידכו", "ודחי", "עשרה", "אלפי", "ככרי", "כספא", "דידי", "אמר", "ליה", "רשע", "עבד", "שקנה", "נכסים", "עבד", "למי", "ונכסים", "למי"]
def paragraph8 : List String := ["אמר", "ליה", "קום", "לבוש", "הני", "מאני", "ורכוב", "האי", "סוסיא", "דבעי", "לך", "מלכא", "אמר", "ליה", "לא", "יכילנא", "עד", "דעיילנא", "לבי", "בני", "ואשקול", "למזייא", "דלאו", "אורח", "ארעא", "לאשתמושי", "במאני", "דמלכא", "הכי"]

def words : List String := paragraph7 ++ paragraph8
abbrev claim1469 (servant : Bool) (silver : Nat) := if servant then 0 else silver
abbrev ready1469 (bath trim : Bool) := bath && trim

def inPassage (p : Person) : Bool :=
  if p = «haman» then decide ((words.drop 0).take 4 = ["אמר", "להו", "במאי", "עסקיתו"]) else
  if p = «mordekhai» then decide ((words.drop 32).take 3 = ["אמר", "ליה", "רשע"]) else
  false

theorem textualCase  :
    (inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 21).take 11 = ["אתא", "מלי", "קומצי", "קמחא", "דידכו", "ודחי", "עשרה", "אלפי", "ככרי", "כספא", "דידי"] ∧
     (words.drop 35).take 7 = ["עבד", "שקנה", "נכסים", "עבד", "למי", "ונכסים", "למי"]) ∧
    (claim1469 true 10000 = 0 ∧ claim1469 false 10000 = 10000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b t : Bool) :
    (inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 44).take 7 = ["קום", "לבוש", "הני", "מאני", "ורכוב", "האי", "סוסיא"] ∧
     (words.drop 56).take 8 = ["לא", "יכילנא", "עד", "דעיילנא", "לבי", "בני", "ואשקול", "למזייא"]) ∧
    (ready1469 b t = false ↔ b = false ∨ t = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases t <;> decide

end Talmud.TheHandfulAndTheRoyalGarments
