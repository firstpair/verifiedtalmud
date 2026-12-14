import VerifiedTalmud.Catalog
/-! 50a:6–7. The flags mark saying “whose food” and saying “to Him whose food”. The second form implies that one might mean someone other than God. The flags mark a context that makes clear who is meant, and the form “to Him”. Who performs miracles is plain, so the form is acceptable there. -/
namespace Talmud.WhoseFoodWeHaveEaten
open Catalog

def paragraph6 : List String := ["אמר", "רבי", "יוחנן", "נברך", "שאכלנו", "משלו", "הרי", "זה", "ת\"ח", "למי", "שאכלנו", "משלו", "הרי", "זה", "בור"]
def paragraph7 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "והא", "אמרינן", "למי", "שעשה", "לאבותינו", "ולנו", "את", "כל", "הנסים", "האלו", "א\"ל", "התם", "מוכחא", "מילתא", "מאן", "עביד", "ניסי", "קודשא", "ב\"ה"]

def words : List String := paragraph6 ++ paragraph7
abbrev scholarlyFormula (saysWhose saysToWhom : Bool) := saysWhose && !saysToWhom
abbrev acceptableToWhom (contextObvious saysToWhom : Bool) := !saysToWhom || contextObvious

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "יוחנן", "נברך"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 17).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (w t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 12 = ["נברך", "שאכלנו", "משלו", "הרי", "זה", "ת\"ח", "למי", "שאכלנו", "משלו", "הרי", "זה", "בור"]) ∧
    (scholarlyFormula w t = true ↔ w = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 6 = ["התם", "מוכחא", "מילתא", "מאן", "עביד", "ניסי"]) ∧
    (acceptableToWhom c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhoseFoodWeHaveEaten
