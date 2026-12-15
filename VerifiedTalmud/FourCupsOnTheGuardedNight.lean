import VerifiedTalmud.Catalog
/-! 109b:4–5. The number is the cups drunk, the flag that it is a night guarded from harm. Drinking in pairs is dangerous on an ordinary night. Passover night is guarded from harmful spirits, so no number of cups is dangerous on it. -/
namespace Talmud.FourCupsOnTheGuardedNight
open Catalog

def paragraph4 : List String := ["ולא", "יפחתו", "לו", "מארבעה:", "היכי", "מתקני", "רבנן", "מידי", "דאתי", "בה", "לידי", "סכנה", "והתניא", "לא", "יאכל", "אדם", "תרי", "ולא", "ישתה", "תרי", "ולא", "יקנח", "תרי", "ולא", "יעשה", "צרכיו", "תרי"]
def paragraph5 : List String := ["אמר", "רב", "נחמן", "אמר", "קרא", "(שמות", "יב,", "מב)", "ליל", "שמורים", "ליל", "המשומר", "ובא", "מן", "המזיקין"]

def words : List String := paragraph4 ++ paragraph5
abbrev pairsDanger (cups : Nat) (guardedNight : Bool) : Bool := !guardedNight && cups % 2 == 0

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 7 = ["לא", "יאכל", "אדם", "תרי", "ולא", "ישתה", "תרי"]) ∧
    (pairsDanger 2 false = true ∧ pairsDanger 4 false = true ∧ pairsDanger 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 5 = ["ליל", "המשומר", "ובא", "מן", "המזיקין"]) ∧
    (pairsDanger 4 true = false ∧ pairsDanger n true = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl⟩

end Talmud.FourCupsOnTheGuardedNight
