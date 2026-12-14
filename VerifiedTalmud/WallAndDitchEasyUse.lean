import VerifiedTalmud.Catalog
/-! 77a:7–9. Use is easy on the side where the wall is level with the ground and hard where it stands ten handbreadths high. The first tradent, written Rabba, is left unnamed. The first flag separates the ditch from the wall and the second marks the courtyard that is level with it. -/
namespace Talmud.WallAndDitchEasyUse
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "(אמר)", "רב", "הונא", "אמר", "רב", "נחמן", "כותל", "שבין", "שתי", "חצירות", "צידו", "אחד", "גבוה", "עשרה", "טפחים", "וצידו", "אחד", "שוה", "לארץ", "נותנין", "אותו", "לזה", "ששוה", "לארץ"]
def paragraph8 : List String := ["משום", "דהוה", "לזה", "תשמישו", "בנחת", "ולזה", "תשמישו", "בקשה", "וכל", "לזה", "בנחת", "ולזה", "בקשה", "נותנין", "אותו", "לזה", "שתשמישו", "בנחת"]
def paragraph9 : List String := ["אמר", "רב", "שיזבי", "אמר", "רב", "נחמן", "חריץ", "שבין", "שתי", "חצירות", "צידו", "אחד", "עמוק", "עשרה", "וצידו", "אחד", "שוה", "לארץ", "נותנין", "אותו", "לזה", "ששוה", "לארץ", "משום", "דהוה", "ליה", "לזה", "תשמישו", "בנחת", "ולזה", "תשמישו", "בקשה", "וכו'"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev easyUse (heightOrDepth : Nat) : Prop := heightOrDepth < 10
abbrev assigned (isDitch levelSide : Bool) := levelSide

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 2 = ["נחמן", "כותל"]) else
  if p = «rav-sheizvi» then decide ((words.drop 46).take 1 = ["שיזבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheizvi» = true ∧
     (words.drop 12).take 9 = ["צידו", "אחד", "גבוה", "עשרה", "טפחים", "וצידו", "אחד", "שוה", "לארץ"]) ∧
    (easyUse 0 ∧ ¬ easyUse 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheizvi» = true ∧
     (words.drop 54).take 8 = ["צידו", "אחד", "עמוק", "עשרה", "וצידו", "אחד", "שוה", "לארץ"]) ∧
    (assigned k l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases l <;> decide

end Talmud.WallAndDitchEasyUse
