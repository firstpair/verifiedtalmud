import VerifiedTalmud.Catalog
/-! 37b:4–5. The view that the fee is for watching the children holds that cantillation is itself Torah. Count the text, the translation, the verse divisions and the cantillation. Rav Ika bar Avin, who transmits this through Rav Ḥananel, has no catalog entry. -/
namespace Talmud.FeeForCantillation
open Catalog

def paragraph4 : List String := ["ולמאן", "דאמר", "שכר", "שימור", "מאי", "טעמא", "לא", "אמר", "שכר", "פיסוק", "טעמים", "קסבר", "(שכר)", "פיסוק", "טעמים", "דאורייתא", "הוא"]
def paragraph5 : List String := ["דאמר", "רב", "איקא", "בר", "אבין", "אמר", "רב", "חננאל", "אמר", "רב", "מאי", "דכתיב", "(נחמיה", "ח,", "ח)", "ויקראו", "בספר", "תורת", "האלהים", "מפורש", "ושום", "שכל", "ויבינו", "במקרא", "ויקראו", "בספר", "תורת", "האלהים", "זה", "מקרא", "מפורש", "זה", "תרגום", "ושום", "שכל", "אלו", "הפסוקים", "ויבינו", "במקרא", "זה", "פיסוק", "טעמים", "ואמרי", "לה", "אלו", "המסורות"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayTakeFee (cantillationIsTorah : Bool) := !cantillationIsTorah

def inPassage (p : Person) : Bool :=
  if p = «rav-chananel» then decide ((words.drop 23).take 2 = ["רב", "חננאל"]) else
  if p = «rav» then decide ((words.drop 25).take 3 = ["אמר", "רב", "מאי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 4 = ["פיסוק", "טעמים", "דאורייתא", "הוא"]) ∧
    (mayTakeFee t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 14 = ["זה", "מקרא", "מפורש", "זה", "תרגום", "ושום", "שכל", "אלו", "הפסוקים", "ויבינו", "במקרא", "זה", "פיסוק", "טעמים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FeeForCantillation
