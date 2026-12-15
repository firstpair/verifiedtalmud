import VerifiedTalmud.Catalog
/-! 89b:12–14. The flag marks the lamb brought with the omer. Its meal offering is two tenths instead of one, but its wine stays a quarter of a hin. The verse is written “its libation” and read “his libation”: the oil of the meal offering is like the wine, a quarter of a hin. -/
namespace Talmud.OmerLambDoubledMealNotOil
open Catalog

def paragraph12 : List String := ["יכול", "כשם", "שמנחתו", "כפולה", "כך", "יינו", "כפול", "תלמוד", "לומר", "(ויקרא", "כג,", "יג)", "ונסכו", "יין", "רביעית", "ההין", "יכול", "לא", "יהא", "יינו", "כפול", "שאינו", "נבלל", "עם", "מנחתו", "אבל", "יהא", "שמנו", "כפול", "שנבלל", "עם", "מנחתו", "תלמוד", "לאמר", "ונסכו", "כל", "נסכיו", "לא", "יהו", "אלא", "רביעית"]
def paragraph13 : List String := ["מאי", "תלמודא", "אמר", "רבי", "אלעזר", "כתיב", "ונסכה", "וקרינן", "ונסכו"]
def paragraph14 : List String := ["כיצד", "נסכה", "דמנחה", "כנסכו", "דיין", "מה", "יין", "רביעית", "אף", "שמן", "נמי", "רביעית"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev tenths (omerLamb : Bool) : Nat := if omerLamb then 2 else 1
abbrev wineQuarters (omerLamb : Bool) : Nat := if omerLamb then 1 else 1
abbrev oilQuarters (omerLamb : Bool) : Nat := wineQuarters omerLamb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 44).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["יכול", "כשם", "שמנחתו", "כפולה", "כך", "יינו", "כפול"]) ∧
    (tenths true = 2 * tenths false ∧ wineQuarters true = wineQuarters false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 43).take 7 = ["אמר", "רבי", "אלעזר", "כתיב", "ונסכה", "וקרינן", "ונסכו"]) ∧
    (oilQuarters true = 1 ∧ oilQuarters true = wineQuarters true ∧ tenths true ≠ oilQuarters true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OmerLambDoubledMealNotOil
