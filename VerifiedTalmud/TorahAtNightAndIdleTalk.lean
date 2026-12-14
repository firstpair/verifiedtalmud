import VerifiedTalmud.Catalog
/-! 12b:8–9. The first flag marks Torah study at night, the second study in this world, likened to night in the second version of his saying. Either reading grants the kindness. The first flag marks one who stops studying Torah, the second one who turns to idle talk. The punishment needs both. -/
namespace Talmud.TorahAtNightAndIdleTalk
open Catalog

def paragraph8 : List String := ["אמר", "ר\"ל", "כל", "העוסק", "בתורה", "בלילה", "הקב\"ה", "מושך", "עליו", "חוט", "של", "חסד", "ביום", "שנאמר", "יומם", "יצוה", "ה'", "חסדו", "ומה", "טעם", "יומם", "יצוה", "ה'", "חסדו", "משום", "ובלילה", "שירה", "עמי", "ואיכא", "דאמרי", "אמר", "ר\"ל", "כל", "העוסק", "בתורה", "בעוה\"ז", "שהוא", "דומה", "ללילה", "הקב\"ה", "מושך", "עליו", "חוט", "של", "חסד", "לעוה\"ב", "שהוא", "דומה", "ליום", "שנאמר", "יומם", "יצוה", "ה'", "חסדו", "ובלילה", "שירה", "עמי"]
def paragraph9 : List String := ["א\"ר", "לוי", "כל", "הפוסק", "מדברי", "תורה", "ועוסק", "בדברי", "שיחה", "מאכילין", "אותו", "גחלי", "רתמים", "שנאמר", "(איוב", "ל,", "ד)", "הקוטפים", "מלוח", "עלי", "שיח", "ושרש", "רתמים", "לחמם", "ומנלן", "דאיקרי", "שמים", "שנאמר", "(דברים", "כו,", "טו)", "השקיפה", "ממעון", "קדשך", "מן", "השמים"]

def words : List String := paragraph8 ++ paragraph9
abbrev graceByDay (studiesAtNight studiesInThisWorld : Bool) : Bool := studiesAtNight || studiesInThisWorld
abbrev punished (stopsTorah idleTalk : Bool) : Bool := stopsTorah && idleTalk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-levi» then decide ((words.drop 57).take 2 = ["א\"ר", "לוי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 2).take 11 = ["כל", "העוסק", "בתורה", "בלילה", "הקב\"ה", "מושך", "עליו", "חוט", "של", "חסד", "ביום"]) ∧
    (graceByDay true w = true ∧ graceByDay false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 59).take 7 = ["כל", "הפוסק", "מדברי", "תורה", "ועוסק", "בדברי", "שיחה"]) ∧
    (punished true true = true ∧ punished false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TorahAtNightAndIdleTalk
