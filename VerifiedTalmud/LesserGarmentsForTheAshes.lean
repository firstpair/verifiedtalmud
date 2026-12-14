import VerifiedTalmud.Catalog
/-! 23b:5–6. The verse juxtaposes the garments he puts on with those he takes off: as those are sacred, so are these, not weekday clothes. The first flag is the juxtaposition; the second weekday clothes. Rabbi Eliezer learns that blemished priests are fit to take out the ashes. Rabbi Eliezer of the baraita is taken to be Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.LesserGarmentsForTheAshes
open Catalog

def paragraph5 : List String := ["תלמוד", "לומר", "ופשט", "את", "בגדיו", "ולבש", "בגדים", "אחרים", "מקיש", "בגדים", "שלובש", "לבגדים", "שפושט", "מה", "להלן", "בגדי", "קודש", "אף", "כאן", "בגדי", "קודש"]
def paragraph6 : List String := ["א\"כ", "מה", "תלמוד", "לומר", "אחרים", "פחותין", "מהן", "רבי", "אליעזר", "אומר", "אחרים", "והוציא", "לימד", "על", "הכהנים", "בעלי", "מומין", "שכשרין", "להוציא", "הדשן"]

def words : List String := paragraph5 ++ paragraph6
abbrev garmentsHoly (juxtaposed weekday : Bool) := juxtaposed && !weekday
abbrev fitForAshes (blemished eliezerView : Bool) := !blemished || eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 8 = ["מה", "להלן", "בגדי", "קודש", "אף", "כאן", "בגדי", "קודש"]) ∧
    (garmentsHoly true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 8 = ["לימד", "על", "הכהנים", "בעלי", "מומין", "שכשרין", "להוציא", "הדשן"]) ∧
    (fitForAshes b true = true ∧ fitForAshes false e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.LesserGarmentsForTheAshes
