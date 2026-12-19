import VerifiedTalmud.Catalog
/-! 98b:10. For mixtures already subject to the majority baseline, use permitted volume per unit forbidden. Either threshold implies a strict majority if any forbidden material is present. This does not transfer the exceptional permission to Rabbi Yehuda’s like-kind case in Abaye’s discussion. The reply distinguishes adding a restriction from deriving a leniency. Locate the interval where the sixtyfold test accepts and the hundredfold one does not. -/
namespace Talmud.StringencyFromTheExceptionalRam
open Catalog

def words : List String := ["אי", "הכי", "למאה", "וס'", "נמי", "לא", "ליגמר"]

def context98bp7 : List String := ["אמר", "אביי", "לא", "נצרכא", "אלא", "לרבי", "יהודה", "דאמר", "מין", "במינו", "לא", "בטיל", "קמ\"ל", "דהכא", "בטיל"]
def context98bp9 : List String := ["ומאי", "חזית", "דגמרי'", "מהאיך", "ליגמר", "מהאי", "חדוש", "הוא", "ומחדוש", "לא", "גמרינן"]
def context98bp11 : List String := ["אטו", "אנן", "לקולא", "גמרינן", "לחומרא", "גמרינן", "דמדאורייתא", "ברובא", "בטיל"]
def enough (ratio permitted prohibited : Nat) := ratio * prohibited ≤ permitted
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context98bp7.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context98bp7.drop 5).take 7 = ["לרבי", "יהודה", "דאמר", "מין", "במינו", "לא", "בטיל"]) else
  false

theorem textualCase (f p : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["אי", "הכי", "למאה", "וס'", "נמי", "לא", "ליגמר"]) ∧
    (((context98bp9.drop 6).take 5 = ["חדוש", "הוא", "ומחדוש", "לא", "גמרינן"] ∧ (context98bp11.drop 4).take 5 = ["לחומרא", "גמרינן", "דמדאורייתא", "ברובא", "בטיל"]) ∧ (0 < f → enough 100 p f → enough 60 p f ∧ f < p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem consequence (p f : Nat) :
    ((words.drop 2).take 5 = ["למאה", "וס'", "נמי", "לא", "ליגמר"]) ∧
    (((context98bp9.drop 6).take 5 = ["חדוש", "הוא", "ומחדוש", "לא", "גמרינן"] ∧ (context98bp11.drop 4).take 5 = ["לחומרא", "גמרינן", "דמדאורייתא", "ברובא", "בטיל"]) ∧ ((enough 60 p f ∧ ¬ enough 100 p f) ↔ 60*f ≤ p ∧ p < 100*f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

end Talmud.StringencyFromTheExceptionalRam
