import VerifiedTalmud.Catalog
/-! 51a:10–13. Consider non-heating insulation after nightfall. Existing insulation may be changed, and transfer supplies a separate ground. Hold the insulation fixed and vary whether part of the pot is exposed. -/
namespace Talmud.ReplacingInsulationAndChangingVessels
open Catalog

def paragraph10 : List String := ["ת\"ר", "אע\"פ", "שאמרו", "אין", "טומנין", "אפילו", "בדבר", "שאינו", "מוסיף", "הבל", "משחשכה", "אם", "בא", "להוסיף", "מוסיף", "כיצד", "הוא", "עושה", "רשב\"ג", "אומר", "נוטל", "את", "הסדינין", "ומניח", "את", "הגלופקרין", "או", "נוטל", "את", "הגלופקרין", "ומניח", "את", "הסדינין"]
def paragraph11 : List String := ["וכן", "היה", "רשב\"ג", "אומר", "לא", "אסרו", "אלא", "אותו", "מיחם", "אבל", "פינה", "ממיחם", "למיחם", "מותר", "השתא", "אקורי", "קא", "מקיר", "לה", "ארתוחי", "קא", "מירתח", "לה"]
def paragraph12 : List String := ["טמן", "וכיסה", "בדבר", "הניטל", "בשבת", "או", "טמן", "בדבר", "שאינו", "ניטל", "בשבת", "וכיסה", "בדבר", "הניטל", "בשבת", "הרי", "זה", "נוטל", "ומחזיר"]
def paragraph13 : List String := ["טמן", "וכיסה", "בדבר", "שאינו", "ניטל", "בשבת", "או", "שטמן", "בדבר", "הניטל", "בשבת", "וכיסה", "בדבר", "שאינו", "ניטל", "בשבת", "אם", "היה", "מגולה", "מקצתו", "נוטל", "ומחזיר", "ואם", "לאו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev wrapAllowed (existing transferred : Bool) := existing || transferred
abbrev liftReturn (coverMovable exposed : Bool) := coverMovable || exposed

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 18).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 4 = ["אם", "בא", "להוסיף", "מוסיף"] ∧
     (words.drop 20).take 6 = ["נוטל", "את", "הסדינין", "ומניח", "את", "הגלופקרין"] ∧
     (words.drop 42).take 5 = ["אבל", "פינה", "ממיחם", "למיחם", "מותר"]) ∧
    (wrapAllowed e true ≠ wrapAllowed e false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 56).take 5 = ["טמן", "וכיסה", "בדבר", "הניטל", "בשבת"] ∧
     (words.drop 61).take 14 = ["או", "טמן", "בדבר", "שאינו", "ניטל", "בשבת", "וכיסה", "בדבר", "הניטל", "בשבת", "הרי", "זה", "נוטל", "ומחזיר"] ∧
     (words.drop 91).take 6 = ["אם", "היה", "מגולה", "מקצתו", "נוטל", "ומחזיר"]) ∧
    (liftReturn true s ≠ liftReturn false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReplacingInsulationAndChangingVessels
