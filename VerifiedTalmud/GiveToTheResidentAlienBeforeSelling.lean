import VerifiedTalmud.Catalog
/-! 21b:9. The first flag marks a resident alien as recipient, the second giving rather than selling. Rabbi Meir learns from “or” that giving to a resident alien precedes selling to a gentile. The first flag marks a duty to sustain the resident alien, the second a duty to sustain the gentile. One is commanded to sustain a resident alien and not a gentile, so the precedence follows from reason; a verse would be needed only if the duties were alike. -/
namespace Talmud.GiveToTheResidentAlienBeforeSelling
open Catalog

def words : List String := ["ור'", "מאיר", "או", "להקדים", "נתינה", "דגר", "למכירה", "דנכרי", "ורבי", "יהודה", "הא", "לא", "צריך", "קרא", "כיון", "דגר", "אתה", "מצווה", "להחיותו", "ונכרי", "אי", "אתה", "מצווה", "להחיותו", "לא", "צריך", "קרא", "סברא", "הוא"]

abbrev givesFirst (toGer gift : Bool) : Bool := toGer && gift
abbrev verseNeeded (sustainGer sustainGentile : Bool) : Bool := sustainGer == sustainGentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["או", "להקדים", "נתינה", "דגר", "למכירה", "דנכרי"]) ∧
    (givesFirst true g = g ∧ givesFirst false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 5 = ["לא", "צריך", "קרא", "סברא", "הוא"]) ∧
    (verseNeeded true false = false ∧ verseNeeded s s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GiveToTheResidentAlienBeforeSelling
