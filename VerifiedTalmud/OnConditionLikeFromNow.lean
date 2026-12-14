import VerifiedTalmud.Catalog
/-! 60b:6–7. The first flag holds that payment to the heirs counts; the second says she paid them after his death. The first tanna holds to me and not to my heirs. The baraita is Rabbi’s view, reported by Rav Huna, that on condition is like from now; the Rabbis disagree and Rav Yehuda follows them. -/
namespace Talmud.OnConditionLikeFromNow
open Catalog

def paragraph6 : List String := ["עד", "כאן", "לא", "פליגי", "אלא", "דמר", "סבר", "לי", "ולא", "ליורשיי", "ומר", "סבר", "אפי'", "ליורשיי", "דכולי", "עלמא", "מיהא", "תנאה", "הוי", "תיובתא", "דרב", "יהודה"]
def paragraph7 : List String := ["אמר", "לך", "רב", "יהודה", "הא", "מני", "רבי", "היא", "דאמר", "רב", "הונא", "אמר", "רבי", "כל", "האומר", "ע\"מ", "כאומר", "מעכשיו", "דמי", "ופליגי", "רבנן", "עליה", "ואנא", "דאמרי", "כרבנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev divorcedAfterDeath (heirsCount paidHeirs : Bool) := heirsCount && paidHeirs
abbrev immediate (rabbiView saidOnCondition : Bool) := rabbiView && saidOnCondition

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 4 = ["אמר", "לך", "רב", "יהודה"]) else
  if p = «rav-huna» then decide ((words.drop 30).take 3 = ["דאמר", "רב", "הונא"]) else
  if p = «rabi» then decide ((words.drop 28).take 2 = ["רבי", "היא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 5 = ["דכולי", "עלמא", "מיהא", "תנאה", "הוי"]) ∧
    (divorcedAfterDeath false p = false ∧ divorcedAfterDeath true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 38).take 6 = ["כאומר", "מעכשיו", "דמי", "ופליגי", "רבנן", "עליה"]) ∧
    (immediate true c = c ∧ immediate false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OnConditionLikeFromNow
