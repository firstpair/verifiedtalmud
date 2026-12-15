import VerifiedTalmud.Catalog
/-! 96a:14–16. The Gemara answers that “this” serves the derivations of Rabbi Elazar ben Azarya and Rabbi Akiva (the latter written as an abbreviation and not named in Lean); anyone the model marks as cited is Rabbi Elazar ben Azarya. “From it” he may not eat, but he eats matza and bitter herbs; the flags mark the Paschal lamb as the food and an uncircumcised eater. -/
namespace Talmud.ThisMonthAndTheUncircumcised
open Catalog

def paragraph14 : List String := ["אלא", "הזה", "למה", "לי", "לכדר'", "אלעזר", "בן", "עזריה", "ור\"ע"]
def paragraph15 : List String := ["אלא", "מעתה", "דכתיב", "(שמות", "יב,", "מח)", "וכל", "ערל", "לא", "יאכל", "בו", "ה\"נ", "דבו", "אינו", "אוכל", "אבל", "אוכל", "בפסח", "דורות", "אמר", "קרא", "(שמות", "יג,", "ה)", "ועבדת"]
def paragraph16 : List String := ["אלא", "בו", "למה", "לי", "בו", "אינו", "אוכל", "אבל", "הוא", "אוכל", "במצה", "ומרור"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mayEatFrom (lamb uncircumcised : Bool) : Bool := !(lamb && uncircumcised)
abbrev cited (p : Person) : Bool := decide (p = «rabbi-elazar-b-azaryah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 5).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 5).take 3 = ["אלעזר", "בן", "עזריה"]) ∧
    (∀ p : Person, cited p = true → p = «rabbi-elazar-b-azaryah») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (u : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 38).take 8 = ["בו", "אינו", "אוכל", "אבל", "הוא", "אוכל", "במצה", "ומרור"]) ∧
    (mayEatFrom true true = false ∧ mayEatFrom false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ThisMonthAndTheUncircumcised
