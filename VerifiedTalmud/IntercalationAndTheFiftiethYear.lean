import VerifiedTalmud.Catalog
/-! 61a:1–2, 61a:3, 61a:6. With Rav Ashi’s suggested analogy, compare including the intercalated month with using twelve months by default. A difference survives even with explicit wording, so the clause need not decide the bare word “day.” Following the baraita, count seven inclusive years starting at 50 for Rabbi Yehuda, or at 51 for the Rabbis. Distinguish the start of a count from permission to sow in the Jubilee. Rabbi Yehuda replies to the objection about five sowing years by pointing to a second exception. Measure the stated ordinary supply against one additional year with equal requirements, leaving ordinary cycles unchanged. -/
namespace Talmud.IntercalationAndTheFiftiethYear
open Catalog

def paragraph1 : List String := ["אילימא", "כדקתני", "למה", "לי", "למימרא", "אלא", "לאו", "דאמר", "שנה", "אלמא", "שנה", "כהשנה", "דמי", "ויום", "נמי", "כהיום", "דיניה"]
def paragraph2 : List String := ["לא", "לעולם", "דאמר", "השנה", "ומהו", "דתימא", "הלך", "אחר", "רוב", "השנים", "ולא", "אית", "בהו", "עיבור", "קא", "משמע", "לן"]
def paragraph3 : List String := ["איבעיא", "להו", "אמר", "יין", "שאני", "טועם", "יובל", "מאי", "שנת", "חמשים", "כלפני", "חמשים", "או", "כלאחר", "חמשים"]
def paragraph6 : List String := ["אמר", "להם", "לדבריכם", "הרי", "הוא", "אומר", "(ויקרא", "כה,", "כא)", "ועשת", "את", "התבואה", "לשלש", "השנים", "הרי", "כאן", "ארבע"]
def context60bp11 : List String := ["אמר", "רב", "אשי", "ת\"ש", "קונם", "יין", "שאני", "טועם", "השנה", "נתעברה", "השנה", "אסור", "בה", "ובעיבורה", "היכי", "דמי"]
def context60bp8 : List String := ["איבעיא", "להו", "אמר", "קונם", "יין", "שאני", "טועם", "יום", "מאי", "דיניה", "כהיום", "או", "כיום", "אחד"]
def context61ap4 : List String := ["ת\"ש", "דתניא", "פלוגתא", "דרבי", "יהודה", "ורבנן", "(ויקרא", "כה,", "י)", "וקדשתם", "את", "שנת", "החמשים", "שנה", "שנת", "החמשים", "אתה", "מונה", "ואי", "אתה", "מונה", "שנת", "חמשים", "ואחת", "מכאן", "אמרו", "יובל", "אינו", "עולה", "למנין", "שבוע", "רבי", "יהודה", "אומר", "יובל", "עולה", "למנין", "שבוע"]
def context61ap5 : List String := ["אמרו", "לו", "לרבי", "יהודה", "הרי", "הוא", "אומר", "(ויקרא", "כה,", "ג)", "שש", "שנים", "תזרע", "שדך", "ואין", "כאן", "אלא", "חמש"]
def context61ap7 : List String := ["אלא", "איכא", "לאוקמה", "בשאר", "שני", "שבוע", "דילי", "נמי", "איכא", "לאוקמה", "בשאר", "שני", "שבוע:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6

def yearLength (extra : Bool) := if extra then 13 else 12
def sabbatical (includesJubilee : Bool) := if includesJubilee then 50+6 else 51+6

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context60bp11.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context61ap4.drop 31).take 7 = ["רבי", "יהודה", "אומר", "יובל", "עולה", "למנין", "שבוע"]) else
  false

theorem addition (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context60bp8.drop 7).take 7 = ["יום", "מאי", "דיניה", "כהיום", "או", "כיום", "אחד"] ∧
     (words.drop 10).take 7 = ["שנה", "כהשנה", "דמי", "ויום", "נמי", "כהיום", "דיניה"] ∧
     (words.drop 23).take 8 = ["הלך", "אחר", "רוב", "השנים", "ולא", "אית", "בהו", "עיבור"]) ∧
    (yearLength e ≠ 12 ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem nextCycle :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 7 = ["שנת", "חמשים", "כלפני", "חמשים", "או", "כלאחר", "חמשים"]) ∧
    (sabbatical true + 1 = sabbatical false ∧ sabbatical true - 51 = 5 ∧ sabbatical false - 51 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem supply (r : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context61ap5.drop 10).take 8 = ["שש", "שנים", "תזרע", "שדך", "ואין", "כאן", "אלא", "חמש"] ∧
     (context61ap7.drop 10).take 3 = ["בשאר", "שני", "שבוע:"] ∧
     (words.drop 58).take 8 = ["ועשת", "את", "התבואה", "לשלש", "השנים", "הרי", "כאן", "ארבע"]) ∧
    (0 < r → 3*r < 4*r ∧ 4*r - 3*r = r) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IntercalationAndTheFiftiethYear
