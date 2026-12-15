import VerifiedTalmud.Catalog
/-! 31b:10. The first flag marks a person of weak constitution, the second exposed beer. Rav holds the concern is exposure, but the bitterness of the hops weakens any venom, so an ordinary person may drink. The flags are as before. Ḥiyya is weak, and even weakened venom harms him, so he does not drink exposed beer. “My son Ḥiyya” is taken to be Rav Ḥiyya bar Rav. -/
namespace Talmud.BeerHopsAndTheWeakSon
open Catalog

def words : List String := ["אלא", "רב", "סבר", "משום", "גילויא", "ואזיל", "מרורא", "דכשותא", "וקלי", "ליה", "זיהריה", "ודלקי", "מלקי", "ליה", "טפי", "וחייא", "ברי", "הואיל", "ולקי", "לא", "נישתי", "מיניה"]

abbrev mayDrink (weak exposed : Bool) : Bool := !(weak && exposed)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אלא", "רב", "סבר"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 15).take 2 = ["וחייא", "ברי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 6).take 5 = ["מרורא", "דכשותא", "וקלי", "ליה", "זיהריה"]) ∧
    (mayDrink false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 15).take 7 = ["וחייא", "ברי", "הואיל", "ולקי", "לא", "נישתי", "מיניה"]) ∧
    (mayDrink true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BeerHopsAndTheWeakSon
