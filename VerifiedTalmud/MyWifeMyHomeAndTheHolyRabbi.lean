import VerifiedTalmud.Catalog
/-! 118b:10–11. The first flag marks the ox, the second his practice of euphemism. Rabbi Yosei is the Tanna Rabbi Yose ben Ḥalafta, to whom the series of “all my days” sayings belongs. The first flag marks never having looked at his circumcision, which both shared; the second marks never putting his hand below his belt, which only Rabbi Yehuda HaNasi did. -/
namespace Talmud.MyWifeMyHomeAndTheHolyRabbi
open Catalog

def paragraph10 : List String := ["אמר", "רבי", "יוסי", "מימי", "לא", "קריתי", "לאשתי", "אשתי", "ולשורי", "שורי", "אלא", "לאשתי", "ביתי", "ולשורי", "שדי"]
def paragraph11 : List String := ["אמר", "ר'", "יוסי", "מימי", "לא", "נסתכלתי", "במילה", "שלי", "איני", "והאמרו", "ליה", "לרבי", "מאי", "טעמא", "קראו", "לך", "רבינו", "הקדוש", "אמר", "להו", "מימי", "לא", "נסתכלתי", "במילה", "שלי", "ברבי", "מילתא", "אחריתי", "הוה", "ביה", "שלא", "הכניס", "ידו", "תחת", "אבנטו", "וא\"ר", "יוסי", "מימי", "לא", "ראו", "קורות", "ביתי", "אימרי", "חלוקי"]

def words : List String := paragraph10 ++ paragraph11
abbrev callsItField (isOx speaksEuphemistically : Bool) := isOx && speaksEuphemistically
abbrev holyTitle (neverLooked handNotBelowBelt : Bool) := neverLooked && handNotBelowBelt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 6 = ["אמר", "רבי", "יוסי", "מימי", "לא", "קריתי"]) else
  if p = «rabi» then decide ((words.drop 24).take 3 = ["והאמרו", "ליה", "לרבי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 4 = ["לאשתי", "ביתי", "ולשורי", "שדי"]) ∧
    (callsItField true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 45).take 5 = ["שלא", "הכניס", "ידו", "תחת", "אבנטו"]) ∧
    (holyTitle true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MyWifeMyHomeAndTheHolyRabbi
