import VerifiedTalmud.Catalog
/-! 77b:17–18. First flag: the portion is taken from the whole; second: it was separated beforehand. “Of it” means from what is still attached. First flag: the sacrificial portions were already removed; second: the animal is an offering. One may not cut up the meat before removing the portions. -/
namespace Talmud.DismemberAfterThePortions
open Catalog

def paragraph17 : List String := ["אמר", "מר", "והקריב", "ממנו", "מן", "המחובר", "אלא", "מעתה", "דכתיב", "(ויקרא", "ד,", "יט)", "ואת", "כל", "חלבו", "ירים", "ממנו", "התם", "מאי", "מחובר", "איכא"]
def paragraph18 : List String := ["כדרב", "חסדא", "אמר", "אבימי", "דאמר", "רב", "חסדא", "אמר", "אבימי", "שלא", "ינתח", "בשר", "קודם", "שיטול", "אימורין"]

def words : List String := paragraph17 ++ paragraph18
abbrev attachedSource (fromWhole separatedFirst : Bool) : Bool := fromWhole && !separatedFirst
abbrev mayDismember (portionsTaken isOffering : Bool) : Bool := !isOffering || portionsTaken

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 21).take 2 = ["כדרב", "חסדא"]) else
  if p = «avimi» then decide ((words.drop 24).take 1 = ["אבימי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 2).take 4 = ["והקריב", "ממנו", "מן", "המחובר"]) ∧
    (attachedSource true false = true ∧ attachedSource f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 30).take 6 = ["שלא", "ינתח", "בשר", "קודם", "שיטול", "אימורין"]) ∧
    (mayDismember false true = false ∧ mayDismember true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DismemberAfterThePortions
