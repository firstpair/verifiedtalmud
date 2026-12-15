import VerifiedTalmud.Catalog
/-! 88b:8–9. Use a two by eight courtyard as a witness. It has sixteen square cubits but cannot fit a four by four square. Rava explains Zeira’s preference for the area reading attributed to Eliezer ben Yaakov. Leave the numbered namesake open. -/
namespace Talmud.RavasExplanationOfZeirasCourtyardReading
open Catalog

def paragraph8 : List String := ["ומאי", "דוחקיה", "דר'", "זירא", "לאוקמה", "למתני'", "כר\"א", "בן", "יעקב", "אמר", "רבא", "מתניתין", "קשיתיה", "מאי", "איריא", "דתני", "חצר", "שהיא", "פחותה", "ליתני", "חצר", "שאין", "בה", "ד'", "אמות", "על", "ד'", "אמות"]
def paragraph9 : List String := ["אלא", "לאו", "ש\"מ", "דר\"א", "בן", "יעקב", "היא", "ש\"מ"]

def words : List String := paragraph8 ++ paragraph9
abbrev areaPass (w h : Nat) := 16 ≤ w*h
abbrev spanPass (w h : Nat) := 4 ≤ w ∧ 4 ≤ h

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 3 = ["חצר", "שהיא", "פחותה"] ∧
     (words.drop 20).take 8 = ["חצר", "שאין", "בה", "ד'", "אמות", "על", "ד'", "אמות"]) ∧
    (areaPass 2 8 ∧ ¬ spanPass 2 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 2 = ["מתניתין", "קשיתיה"] ∧
     (words.drop 30).take 6 = ["ש\"מ", "דר\"א", "בן", "יעקב", "היא", "ש\"מ"]) ∧
    ((areaPass 2 h ∧ ¬ spanPass 2 h) ↔ 8 ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold areaPass spanPass; omega

end Talmud.RavasExplanationOfZeirasCourtyardReading
