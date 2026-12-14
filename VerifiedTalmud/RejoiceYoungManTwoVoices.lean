import VerifiedTalmud.Catalog
/-! 63b:3–4. Code the evil inclination as 1 and the good inclination as 2. Code Torah study as 3 and good deeds as 4. -/
namespace Talmud.RejoiceYoungManTwoVoices
open Catalog

def paragraph3 : List String := ["אמר", "רב", "הונא", "מאי", "דכתיב", "(קהלת", "יא,", "ט)", "שמח", "בחור", "בילדותך", "ויטיבך", "לבך", "בימי", "בחורותיך", "והלך", "בדרכי", "לבך", "ובמראה", "עיניך", "ודע", "כי", "על", "כל", "אלה", "יביאך", "האלהים", "במשפט", "עד", "כאן", "דברי", "יצר", "הרע", "מכאן", "ואילך", "דברי", "יצר", "טוב"]
def paragraph4 : List String := ["ריש", "לקיש", "אמר", "עד", "כאן", "לדברי", "תורה", "מכאן", "ואילך", "למעשים", "טובים:"]

def words : List String := paragraph3 ++ paragraph4
abbrev voice (secondHalf : Bool) (first second : Nat) : Nat := if secondHalf then second else first

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 38).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 28).take 10 = ["עד", "כאן", "דברי", "יצר", "הרע", "מכאן", "ואילך", "דברי", "יצר", "טוב"]) ∧
    (voice false 1 2 = 1 ∧ voice true 1 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 7 = ["עד", "כאן", "לדברי", "תורה", "מכאן", "ואילך", "למעשים"]) ∧
    (voice false 3 4 = 3 ∧ voice true 3 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RejoiceYoungManTwoVoices
