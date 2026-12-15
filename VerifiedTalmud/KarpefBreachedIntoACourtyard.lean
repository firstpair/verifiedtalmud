import VerifiedTalmud.Catalog
/-! 25b:5–7. The first flag marks the courtyard, the second a breach along its full width. In the courtyard one may carry, in the karpef one may not. The space of the fallen walls adds to the karpef, enlarging it beyond its limit; the karpef (first flag false), once fully breached, is prohibited. -/
namespace Talmud.KarpefBreachedIntoACourtyard
open Catalog

def paragraph5 : List String := ["דאמר", "רב", "חסדא", "קרפף", "שנפרץ", "במלואו", "לחצר", "חצר", "מותרת", "וקרפף", "אסור"]
def paragraph6 : List String := ["חצר", "מאי", "טעמא", "דאית", "ליה", "גיפופי", "והא", "זמנין", "דמשכחת", "לה", "איפכא"]
def paragraph7 : List String := ["אלא", "משום", "דאמרינן", "זה", "אויר", "מחיצות", "מייתרו", "וזה", "אין", "אויר", "מחיצות", "מייתרו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev carryAllowed (isCourtyard fullyBreached : Bool) : Bool := isCourtyard || !fullyBreached

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["דאמר", "רב", "חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 4 = ["חצר", "מותרת", "וקרפף", "אסור"]) ∧
    (carryAllowed true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 25).take 4 = ["זה", "אויר", "מחיצות", "מייתרו"]) ∧
    (carryAllowed false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.KarpefBreachedIntoACourtyard
