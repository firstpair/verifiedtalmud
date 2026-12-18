import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 51b:14–17. A fish with scales is kosher; one with fins but no scales is not. The flags mark fins and scales. Every fish with scales also has fins, so among possible fish the rule by scales alone gives the same result as the rule by both signs; Rabbi Abbahu answers that fins are written to magnify the Torah. -/
namespace Talmud.FinsAndScales
open Catalog

def paragraph14 : List String := ["גמ׳", "כל", "שיש", "לו", "קשקשת", "דג", "טהור", "יש", "שיש", "לו", "סנפיר", "ואין", "לו", "קשקשת", "דג", "טמא", "מכדי", "אנן", "אקשקשת", "סמכינן", "סנפיר", "דכתב", "רחמנא", "למה", "לי"]
def paragraph15 : List String := ["אי", "לא", "כתב", "רחמנא", "סנפיר", "הוה", "אמינא", "מאי", "קשקשת", "דכתיב", "סנפיר", "ואפילו", "דג", "טמא", "כתב", "רחמנא", "סנפיר", "וקשקשת"]
def paragraph16 : List String := ["והשתא", "דכתב", "רחמנא", "סנפיר", "וקשקשת", "מנלן", "דקשקשת", "לבושא", "הוא", "דכתיב", "(שמואל", "א", "יז,", "ה)", "ושריון", "קשקשים", "הוא", "לבוש"]
def paragraph17 : List String := ["ולכתוב", "רחמנא", "קשקשת", "ולא", "בעי", "סנפיר", "א\"ר", "אבהו", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "(ישעיהו", "מב,", "כא)", "יגדיל", "תורה", "ויאדיר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev kosherFish (_fins scales : Bool) : Bool := scales
abbrev possible (fins scales : Bool) : Bool := !scales || fins

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 68).take 1 = ["אבהו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((paragraph17.drop 10).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (f : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     (words.drop 7).take 9 = ["יש", "שיש", "לו", "סנפיר", "ואין", "לו", "קשקשת", "דג", "טמא"]) ∧
    (kosherFish true false = false ∧ kosherFish f true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f s : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     (words.drop 61).take 6 = ["ולכתוב", "רחמנא", "קשקשת", "ולא", "בעי", "סנפיר"]) ∧
    (possible f s = true → kosherFish f s = (f && s))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.FinsAndScales
