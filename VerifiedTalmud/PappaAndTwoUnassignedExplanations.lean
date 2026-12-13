import VerifiedTalmud.Catalog
/-! 100a:1–2. Encode the two proposed reasons by distinct values. Knowing either assignment determines the other because the speakers take different positions. This does not identify either speaker’s actual view. Even a complete list of the two reasons with no named assignment cannot determine Rav Pappa’s position. Both opposite assignments fit. -/
namespace Talmud.PappaAndTwoUnassignedExplanations
open Catalog

def paragraph1 : List String := ["בריה", "בפני", "עצמה", "נינהו", "עבד", "נמי", "דלמא", "אתי", "לאסוקי", "מתרומה", "ליוחסין", "ערל", "וטמא", "משום", "דמאיסי", "נושא", "אשה", "שאינה", "הוגנת", "לו", "משום", "קנסא", "אלא", "אשה", "מאי", "טעמא", "לא"]
def paragraph2 : List String := ["פליגי", "בה", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "חד", "אמר", "משום", "גרושה", "וחד", "אמר", "משום", "יחוד"]

def words : List String := paragraph1 ++ paragraph2
def fits (p h : Bool) := p != h

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 29).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 31).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (p h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 27).take 9 = ["פליגי", "בה", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע"] ∧
     (words.drop 36).take 8 = ["חד", "אמר", "משום", "גרושה", "וחד", "אמר", "משום", "יחוד"]) ∧
    (fits p h = true ↔ h = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 22).take 5 = ["אלא", "אשה", "מאי", "טעמא", "לא"] ∧
     (words.drop 36).take 8 = ["חד", "אמר", "משום", "גרושה", "וחד", "אמר", "משום", "יחוד"]) ∧
    ((∀ p, fits p (!p) = true) ∧ ¬ ∃ f : Bool → Bool, ∀ a b, fits a b = true → f (fits a b) = a) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide,?_⟩; rintro ⟨f,h⟩; have e := (h true false rfl).symm.trans (h false true rfl); contradiction

end Talmud.PappaAndTwoUnassignedExplanations
