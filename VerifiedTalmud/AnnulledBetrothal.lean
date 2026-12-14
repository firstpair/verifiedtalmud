import VerifiedTalmud.Catalog
/-! 33a:9–10. Whoever betroths does so on the Sages’ terms, so they can void a betrothal of money. Ravina asks Rav Ashi. The answer is that the Sages deemed the act licentious. -/
namespace Talmud.AnnulledBetrothal
open Catalog

def paragraph9 : List String := ["ומי", "איכא", "מידי", "דמדאורייתא", "בטל", "גיטא", "ומשום", "מה", "כח", "ב\"ד", "יפה", "שרינן", "אשת", "איש", "לעלמא", "אין", "כל", "דמקדש", "אדעתא", "דרבנן", "מקדש", "ואפקעינהו", "רבנן", "לקידושין", "מיניה"]
def paragraph10 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "תינח", "דקדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר", "שויוה", "רבנן", "לבעילתו", "בעילת", "זנות:"]

def words : List String := paragraph9 ++ paragraph10
abbrev annulled (byMoney byIntercourse declaredLicentious : Bool) := byMoney || (byIntercourse && declaredLicentious)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 28).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 21).take 4 = ["ואפקעינהו", "רבנן", "לקידושין", "מיניה"]) ∧
    (annulled true b d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 33).take 5 = ["קדיש", "בביאה", "מאי", "איכא", "למימר"]) ∧
    (annulled false true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AnnulledBetrothal
