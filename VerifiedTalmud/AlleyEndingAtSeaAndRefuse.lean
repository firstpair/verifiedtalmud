import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 99b:17–19. The flags record a statement of permission and a statement of prohibition. Neither was given. Count one explanation for withholding permission and one for withholding prohibition. -/
namespace Talmud.AlleyEndingAtSeaAndRefuse
open Catalog

def paragraph17 : List String := ["והא", "רבין", "בר", "רב", "אדא", "אמר", "רבי", "יצחק", "מעשה", "במבוי", "אחד", "שצידו", "אחד", "כלה", "לים", "וצידו", "אחד", "כלה", "לאשפה", "ובא", "מעשה", "לפני", "רבי", "ולא", "אמר", "בו", "לא", "איסור", "ולא", "היתר"]
def paragraph18 : List String := ["היתר", "לא", "אמר", "בו", "דחיישינן", "שמא", "תנטל", "אשפה", "ויעלה", "הים", "שירטון"]
def paragraph19 : List String := ["איסור", "לא", "אמר", "בו", "דהא", "קיימין", "מחיצות"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev ruled (permit forbid : Bool) := permit || forbid

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((words.drop 1).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 1 = ["יצחק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((paragraph17.drop 21).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase (p f : Bool) :
    (participant «rabi» = true) ∧
    ((inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 23).take 7 = ["ולא", "אמר", "בו", "לא", "איסור", "ולא", "היתר"]) ∧
    (ruled p f = false ↔ p = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence (a b : Nat) :
    (participant «rabi» = true) ∧
    ((inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 30).take 4 = ["היתר", "לא", "אמר", "בו"] ∧
     (words.drop 41).take 4 = ["איסור", "לא", "אמר", "בו"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AlleyEndingAtSeaAndRefuse
