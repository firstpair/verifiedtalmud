import VerifiedTalmud.Catalog
/-! 77a:11. Track fuel permission and extension of the altar rule to the ramp in that order. For the Rabbis the expression limits both to the specified leaven and honey. Rabbi Eliezer applies the limitation to the ramp, leaving the fuel reading available in the mixed-limbs dispute. Only the first component can differ. -/
namespace Talmud.TwoRestrictionsFromThem
open Catalog

def words : List String := ["ורבנן", "תרתי", "שמע", "מינה"]

def context77ap10 : List String := ["ורבי", "אליעזר", "אותם", "הוא", "דרבאי", "לך", "כבש", "כמזבח", "אבל", "מידי", "אחריני", "לא"]
def context77ap8 : List String := ["גמ׳", "מ\"ט", "דרבי", "אליעזר", "אמר", "קרא", "(ויקרא", "ב,", "יב)", "ואל", "המזבח", "לא", "יעלו", "לריח", "ניחוח", "לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשם", "עצים"]
def context77ap9 : List String := ["ורבנן", "מיעט", "רחמנא", "אותם", "אותם", "הוא", "דאי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשם", "עצים", "אבל", "מידי", "אחרינא", "לא"]
def rules (rabbis named : Bool) := (named || !rabbis, named)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context77ap10.drop 0).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (named : Bool) :
    ((words.drop 0).take 4 = ["ורבנן", "תרתי", "שמע", "מינה"]) ∧
    (((context77ap8.drop 15).take 10 = ["לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשם", "עצים"] ∧ (context77ap9.drop 9).take 9 = ["אבל", "אתה", "מעלה", "לשם", "עצים", "אבל", "מידי", "אחרינא", "לא"] ∧ (context77ap10.drop 2).take 10 = ["אותם", "הוא", "דרבאי", "לך", "כבש", "כמזבח", "אבל", "מידי", "אחריני", "לא"]) ∧ (rules true named = (named, named))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases named <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 3 = ["תרתי", "שמע", "מינה"]) ∧
    (((context77ap8.drop 15).take 10 = ["לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשם", "עצים"] ∧ (context77ap9.drop 9).take 9 = ["אבל", "אתה", "מעלה", "לשם", "עצים", "אבל", "מידי", "אחרינא", "לא"] ∧ (context77ap10.drop 2).take 10 = ["אותם", "הוא", "דרבאי", "לך", "כבש", "כמזבח", "אבל", "מידי", "אחריני", "לא"]) ∧ ((rules true n).2 = (rules false n).2 ∧ (rules true n ≠ rules false n ↔ n = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TwoRestrictionsFromThem
