import VerifiedTalmud.Catalog
/-! 62a:11–12. The flags mark that the pure items were handled after the second washing and that he was particular about the stain. Items handled before the second washing remain pure. The flags are as before. Items handled after the second washing are impure, since he was particular about the stain and it disappeared. א"ר זירא is Rabbi Zeira. -/
namespace Talmud.StainWashedTwiceWithSevenSubstances
open Catalog

def paragraph11 : List String := ["תניא", "אידך", "העביר", "עליו", "שבעה", "סמנין", "ולא", "עבר", "שנאן", "ועבר", "טהרותיו", "טהורות"]
def paragraph12 : List String := ["א\"ר", "זירא", "לא", "שנו", "אלא", "הטהרות", "שנעשו", "בין", "תכבוסת", "ראשונה", "לשניה", "אבל", "טהרות", "שנעשו", "אחר", "תכבוסת", "שניה", "טהרותיו", "טמאות", "שהרי", "הקפיד", "עליו", "ועבר"]

def words : List String := paragraph11 ++ paragraph12
abbrev itemsPure (afterSecondWash particular : Bool) : Bool := !(afterSecondWash && particular)
abbrev rubs (substances times : Nat) : Nat := substances * times

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 13).take 1 = ["זירא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 8).take 4 = ["שנאן", "ועבר", "טהרותיו", "טהורות"]) ∧
    (itemsPure false p = true ∧ itemsPure true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a p : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 31).take 4 = ["שהרי", "הקפיד", "עליו", "ועבר"]) ∧
    (itemsPure a p = false ↔ a = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.StainWashedTwiceWithSevenSubstances
