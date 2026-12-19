import VerifiedTalmud.Catalog
/-! 82a:1. Index a folded bill by the number of ties and signatures. Every example in the decreasing sequence has one unmatched tie. That pattern supports Rabbi Yoḥanan’s limit on completion by a relative. With two more ties than signatures the deficit cannot equal that of any of the listed pairs. This is a limit on the inference from the examples. -/
namespace Talmud.OneMissingWitness
open Catalog

def words : List String := ["דקא", "מדלג", "ותני", "חד", "חד", "שמע", "מינה"]

def context81bp26 : List String := ["אמר", "רב", "אשי", "מתניתא", "נמי", "דיקא"]
def context81bp25 : List String := ["אמר", "רבי", "יוחנן", "לא", "הוכשרו", "בו", "אלא", "עד", "אחד", "קרוב", "בלבד", "אבל", "תרי", "לא", "דלמא", "אתי", "לקיומי", "בתרי", "קרובים", "וחד", "כשר"]
def gap (ties signatures : Nat) := ties - signatures
def listedPair (n : Nat) := (n+1,n)
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context81bp26.drop 0).take 6 = ["אמר", "רב", "אשי", "מתניתא", "נמי", "דיקא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context81bp25.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["דקא", "מדלג", "ותני", "חד", "חד"]) ∧
    (gap (listedPair n).1 (listedPair n).2 = 1) := by
  refine ⟨by decide, ?_⟩
  simp [listedPair, gap]

theorem consequence (s n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["חד", "חד", "שמע", "מינה"]) ∧
    (gap (s+2) s ≠ gap (listedPair n).1 (listedPair n).2) := by
  refine ⟨by decide, ?_⟩
  simp [listedPair,gap] <;> omega

end Talmud.OneMissingWitness
