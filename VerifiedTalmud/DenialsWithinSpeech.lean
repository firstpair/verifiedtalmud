import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DenialsWithinSpeech
open Catalog

/- SOURCE: Shevuot 32a:16–18.
MODELING: Compare exact simultaneity and Rabbi Yohanan's short-interval suggestion for the two denials. Order their reference times and let the window be an inclusive maximal gap. Do not identify it with the sum of both speeches. -/

def exactTime (p : Person) (first : Nat) (second : Nat) := p=«rav-chisda» ∧ second=first

def shortTime (p : Person) (first : Nat) (second : Nat) (window : Nat) := p=«rabbi-yochanan-b-napacha» ∧ first≤second ∧ second≤first+window

def attribution16 : List String := ["אמר", "רב", "חסדא", "הא", "מני", "ר'", "יוסי", "הגלילי", "היא", "דאמר", "אפשר", "לצמצם"]
def attribution18 : List String := ["א\"ל", "רב", "אחא", "מדיפתי", "לרבינא", "מכדי", "תוך", "כדי", "דיבור", "כמה", "הוי", "כדי", "שאילת", "תלמיד", "לרב", "(איכא", "דאמרי", "כדי", "שאילת", "הרב", "לתלמיד)", "עד", "דאמרי", "שבועה", "שאין", "אנו", "יודעין", "לך", "עדות", "טובא", "הוי", "א\"ל", "כל", "אחד", "ואחד", "תוך", "דיבורו", "של", "חבירו:"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution16.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yose-hagelili» then decide ((attribution16.drop 5).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  if p = «rav-aha-of-difti» then decide ((attribution18.drop 1).take 3 = ["רב", "אחא", "מדיפתי"]) else
  if p = «ravina-(i)» then decide ((attribution18.drop 4).take 1 = ["לרבינא"]) else
  false

theorem addedPairs (first : Nat) (second : Nat) (window : Nat) : (participant «rabbi-yose-hagelili» = true ∧
     participant «rav-aha-of-difti» = true ∧
     participant «ravina-(i)» = true) ∧
    (shortTime «rabbi-yochanan-b-napacha» first second window ∧ ¬exactTime «rav-chisda» first second ↔ first<second ∧ second-first≤window) := by
  refine ⟨by decide, ?_⟩
  unfold exactTime shortTime at *
  grind

theorem variantGreetings (first : Nat) (second small large : Nat) : (participant «rav-chisda» = true ∧
     participant «rabbi-yose-hagelili» = true ∧
     participant «rav-aha-of-difti» = true ∧
     participant «ravina-(i)» = true) ∧
    (small≤large → (shortTime «rabbi-yochanan-b-napacha» first second large ∧ ¬shortTime «rabbi-yochanan-b-napacha» first second small ↔ first+small<second ∧ second≤first+large)) := by
  refine ⟨by decide, ?_⟩
  unfold shortTime at *
  grind

end Talmud.DenialsWithinSpeech
