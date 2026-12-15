import VerifiedTalmud.Catalog
/-! 4b:6–9. Assume two different materials. The objection proposes extending the prohibition beyond wool and linen for actual wearing because of greater benefit. Use the reply equating wearing with placing. This clears the way for the separate fringes question without deciding its answer. -/
namespace Talmud.TheSchoolOfYishmaelOnMixedFabric
open Catalog

def paragraph6 : List String := ["מכדי", "כתב", "ובגד", "כלאים", "שעטנז", "לא", "יעלה", "עליך", "ותנא", "דבי", "רבי", "ישמעאל", "הואיל", "ונאמרו", "בתורה", "סתם", "בגדים", "ופרט", "לך", "הכתוב", "באחד", "מהן", "צמר", "ופשתים", "אף", "כל", "צמר", "ופשתים", "צמר", "ופשתים", "דכתב", "רחמנא", "ל\"ל", "ש\"מ", "לאפנויי"]
def paragraph7 : List String := ["ואכתי", "איצטריך", "סד\"א", "העלאה", "היא", "דלא", "נפיש", "הנאתה", "אבל", "לבישה", "דנפיש", "הנייתה", "כל", "תרי", "מיני", "אסר", "רחמנא", "כתב", "רחמנא", "צמר", "ופשתים"]
def paragraph8 : List String := ["א\"כ", "לשתוק", "קרא", "מיניה", "ותיתי", "שעטנז", "שעטנז", "מהעלאה"]
def paragraph9 : List String := ["ותנא", "דבי", "ר'", "ישמעאל", "טעמא", "דכתב", "רחמנא", "צמר", "ופשתים", "הא", "לאו", "הכי", "כלאים", "בציצית", "ה\"א", "דאסר", "רחמנא", "והכתיב", "(במדבר", "טו,", "לח)", "ועשו", "להם", "ציצית", "על", "כנפי", "בגדיהם"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev forbidden (broad worn woolLinen : Bool) := woolLinen || (broad && worn)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 10).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (w m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 4 = ["אף", "כל", "צמר", "ופשתים"] ∧
     (words.drop 43).take 9 = ["אבל", "לבישה", "דנפיש", "הנייתה", "כל", "תרי", "מיני", "אסר", "רחמנא"]) ∧
    (forbidden true w m ≠ forbidden false w m ↔ w = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 60).take 4 = ["ותיתי", "שעטנז", "שעטנז", "מהעלאה"] ∧
     (words.drop 76).take 2 = ["כלאים", "בציצית"]) ∧
    (forbidden false true m = forbidden false false m ∧ forbidden false true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheSchoolOfYishmaelOnMixedFabric
