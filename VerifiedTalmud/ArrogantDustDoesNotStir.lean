import VerifiedTalmud.Catalog
/-! 5a:10–11. The first flag says the person is arrogant, the second that the verse’s “hewing” is the hewing of an asheira. Rabbi Elazar, the Amora Rabbi Elazar ben Pedat, compares him to an asheira that is hewn down. The first flag says the person is arrogant, the second that he made himself a neighbour of the dust in his lifetime. Only the lowly rise from the dust at the resurrection. -/
namespace Talmud.ArrogantDustDoesNotStir
open Catalog

def paragraph10 : List String := ["א\"ר", "אלעזר", "כל", "אדם", "שיש", "בו", "גסות", "הרוח", "ראוי", "לגדעו", "כאשירה", "כתיב", "הכא", "(ישעיהו", "י,", "לג)", "ורמי", "הקומה", "גדועים", "וכתיב", "התם", "(דברים", "ז,", "ה)", "ואשיריהם", "תגדעון"]
def paragraph11 : List String := ["וא\"ר", "אלעזר", "כל", "אדם", "שיש", "בו", "גסות", "הרוח", "אין", "עפרו", "ננער", "שנא'", "(ישעיהו", "כו,", "יט)", "הקיצו", "ורננו", "שכני", "עפר", "שכבי", "בעפר", "לא", "נאמר", "אלא", "שכני", "עפר", "מי", "שנעשה", "שכן", "לעפר", "בחייו"]

def words : List String := paragraph10 ++ paragraph11
abbrev fitToHew (arrogant asheiraLike : Bool) : Bool := arrogant && asheiraLike
abbrev dustStirs (arrogant neighbourOfDust : Bool) : Bool := !arrogant && neighbourOfDust

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 9 = ["כל", "אדם", "שיש", "בו", "גסות", "הרוח", "ראוי", "לגדעו", "כאשירה"]) ∧
    (fitToHew a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 28).take 9 = ["כל", "אדם", "שיש", "בו", "גסות", "הרוח", "אין", "עפרו", "ננער"]) ∧
    (dustStirs true n = false ∧ dustStirs false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ArrogantDustDoesNotStir
