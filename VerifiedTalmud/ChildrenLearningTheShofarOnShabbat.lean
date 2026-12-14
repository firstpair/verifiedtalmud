import VerifiedTalmud.Catalog
/-! 33a:7–8. The first flag marks a child learning, the second Shabbat. Rabbi Elazar (the Amora, Rabbi Elazar ben Pedat) says this applies even on Shabbat. The first flag marks the first clause, which encourages children to sound, the second the later clause, which only says not to stop them. Read together they clash. -/
namespace Talmud.ChildrenLearningTheShofarOnShabbat
open Catalog

def paragraph7 : List String := ["אבל", "מתעסקין", "בהם", "עד", "שילמדו:", "אמר", "רבי", "אלעזר", "אפילו", "בשבת", "תנ\"ה", "מתעסקין", "בהן", "עד", "שילמדו", "אפילו", "בשבת", "ואין", "מעכבין", "התינוקות", "מלתקוע", "בשבת", "ואין", "צריך", "לומר", "ביום", "טוב"]
def paragraph8 : List String := ["הא", "גופא", "קשיא", "אמרת", "מתעסקין", "בהן", "עד", "שילמדו", "ואפילו", "בשבת", "אלמא", "לכתחלה", "אמרינן", "תקעו", "והדר", "תנא", "אין", "מעכבין", "עכובא", "הוא", "דלא", "מעכבין", "הא", "לכתחלה", "לא", "אמרינן", "תקעו"]

def words : List String := paragraph7 ++ paragraph8
abbrev soundingAllowed (childLearning onShabbat : Bool) : Bool := childLearning || !onShabbat
abbrev clausesClash (encourage onlyNotPrevent : Bool) : Bool := encourage && onlyNotPrevent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 4 = ["אמר", "רבי", "אלעזר", "אפילו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 1).take 9 = ["מתעסקין", "בהם", "עד", "שילמדו:", "אמר", "רבי", "אלעזר", "אפילו", "בשבת"]) ∧
    (soundingAllowed true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 45).take 9 = ["עכובא", "הוא", "דלא", "מעכבין", "הא", "לכתחלה", "לא", "אמרינן", "תקעו"]) ∧
    (clausesClash true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildrenLearningTheShofarOnShabbat
