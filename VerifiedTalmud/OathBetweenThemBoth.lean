import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39b:5–7. Rabbi Shimon ben Tarfon reads “the oath of the Lord shall be between them both”: the oath falls on both. The first flag says the person swore, the second that he administered the oath. Because of Rava’s cane: a man hid the money in a hollow cane and swore he had returned it. The first flag is the oath’s plain sense, the second his private reservation; when the oath is taken by the court’s understanding only the plain sense counts. -/
namespace Talmud.OathBetweenThemBoth
open Catalog

def paragraph5 : List String := ["אם", "אמר", "איני", "נשבע", "פוטרין", "אותו", "מיד", "ואם", "אמר", "הריני", "נשבע", "העומדים", "שם", "אומרים", "זה", "לזה", "(במדבר", "טז,", "כו)", "סורו", "נא", "מעל", "אהלי", "האנשים", "הרשעים", "האלה:", "בשלמא", "ההוא", "דקא", "משתבע", "קאי", "באיסורא", "אלא", "ההוא", "דקא", "משבע", "ליה", "אמאי"]
def paragraph6 : List String := ["ההוא", "מיבעי", "ליה", "כדתניא", "ר\"ש", "בן", "טרפון", "אומר", "(שמות", "כב,", "י)", "שבועת", "ה'", "תהיה", "בין", "שניהם", "מלמד", "שחלה", "שבועה", "על", "שניהם:"]
def paragraph7 : List String := ["וכשמשביעין", "אותו", "אומרים", "לו", "הוי", "יודע", "שלא", "על", "דעתך", "וכו':", "למה", "לי", "למימרא", "ליה", "הכי", "משום", "קניא", "דרבא:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev punishedForFalseOath (swore administered : Bool) : Bool := swore || administered
abbrev bindingSense (plainSense reservation byCourtsIntent : Bool) : Bool := if byCourtsIntent then plainSense else reservation

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-tarfon» then decide ((words.drop 42).take 4 = ["ר\"ש", "בן", "טרפון", "אומר"]) else
  if p = «rava» then decide ((words.drop 74).take 3 = ["משום", "קניא", "דרבא:"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «shimon-b-tarfon» = true ∧
     inPassage «rava» = true ∧
     (words.drop 54).take 4 = ["מלמד", "שחלה", "שבועה", "על"]) ∧
    (punishedForFalseOath false true = true ∧ (punishedForFalseOath s a = false ↔ s = false ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (l p : Bool) :
    (inPassage «shimon-b-tarfon» = true ∧
     inPassage «rava» = true ∧
     (words.drop 69).take 5 = ["למה", "לי", "למימרא", "ליה", "הכי"]) ∧
    (bindingSense l p true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.OathBetweenThemBoth
