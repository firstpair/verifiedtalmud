import VerifiedTalmud.Catalog
/-! 57b:14–15. “And he slaughters it” (Leviticus 3:2), “and he shall slaughter it” (3:8) and again (3:13): one each, three superfluous verses. You slaughter non-sacred animals far from the place, not near it: non-sacred animals are not to be slaughtered in the Temple courtyard. The flags mark distance from the Temple and the courtyard. -/
namespace Talmud.ThreeSuperfluousSlaughterings
open Catalog

def paragraph14 : List String := ["אלא", "אמר", "אביי", "מהכא", "(ויקרא", "ג,", "ב)", "ושחטו", "(ויקרא", "ג,", "ח)", "ושחט", "אותו", "(ויקרא", "ג,", "יג)", "ושחט", "אותו", "תלתא", "קראי", "יתירי", "מה", "תלמוד", "לומר"]
def paragraph15 : List String := ["לפי", "שנאמר", "(דברים", "יב,", "כא)", "כי", "ירחק", "ממך", "המקום", "וזבחת", "ברחוק", "מקום", "אתה", "זובח", "ואי", "אתה", "זובח", "במקום", "קרוב", "פרט", "לחולין", "שלא", "ישחטו", "בעזרה"]

def words : List String := paragraph14 ++ paragraph15
abbrev extraVerses (a b c : Nat) : Nat := a + b + c
abbrev mayEatSlaughtered (farFromTemple inCourtyard : Bool) : Bool := farFromTemple && !inCourtyard

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 3 = ["תלתא", "קראי", "יתירי"]) ∧
    (a = 1 → b = 1 → c = 1 → extraVerses a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold extraVerses
  omega

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 43).take 5 = ["פרט", "לחולין", "שלא", "ישחטו", "בעזרה"]) ∧
    (mayEatSlaughtered f true = false ∧ mayEatSlaughtered true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreeSuperfluousSlaughterings
