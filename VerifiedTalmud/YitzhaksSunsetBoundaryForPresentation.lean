import VerifiedTalmud.Catalog
/-! 56a:13. Use the aligned patronymic Avudimi with the fuller spelling in this text. Model sunset as an exclusive boundary. Take the first sunset after slaughter and put all events on a single ordered time scale. This records the proposed derivation. -/
namespace Talmud.YitzhaksSunsetBoundaryForPresentation
open Catalog

def words : List String := ["אמר", "רב", "יצחק", "בר", "אבודימי", "מנין", "לדם", "שנפסל", "בשקיעת", "החמה", "שנאמר", "(ויקרא", "ז,", "טז)", "ביום", "הקריבו", "את", "זבחו", "יאכל", "ביום", "שאתה", "זובח", "אתה", "מקריב", "ביום", "שאי", "אתה", "זובח", "אי", "אתה", "מקריב"]

abbrev teacher := «rav-yitzhak-b-avudimi»
abbrev timely (slaughter presentation sunset : Nat) := slaughter ≤ presentation ∧ presentation < sunset

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 1).take 4 = ["רב", "יצחק", "בר", "אבודימי"]) else
  false

theorem textualCase (s t : Nat) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 0).take 10 = ["אמר", "רב", "יצחק", "בר", "אבודימי", "מנין", "לדם", "שנפסל", "בשקיעת", "החמה"]) ∧
    (teacher = «rav-yitzhak-b-avudimi» ∧ ¬ timely s t t) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · unfold timely
    omega

theorem consequence (s p t : Nat) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 19).take 12 = ["ביום", "שאתה", "זובח", "אתה", "מקריב", "ביום", "שאי", "אתה", "זובח", "אי", "אתה", "מקריב"]) ∧
    (s ≤ p → (¬ timely s p t ↔ t ≤ p)) := by
  refine ⟨by decide, ?_⟩
  unfold timely
  omega

end Talmud.YitzhaksSunsetBoundaryForPresentation
