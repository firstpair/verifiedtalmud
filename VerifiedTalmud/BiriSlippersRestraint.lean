import VerifiedTalmud.Catalog
/-! 51a:4–6. The flags record that the act is permitted in law and that the town treats it as forbidden. Count whole cubits carried in the public domain against the limit of four. -/
namespace Talmud.BiriSlippersRestraint
open Catalog

def paragraph4 : List String := ["יוצאים", "בקורדקיסון", "בשבת", "ואין", "יוצאין", "בקורדקיסון", "בשבת", "בבירי", "ומעשה", "ביהודה", "והלל", "בניו", "של", "רבן", "גמליאל", "שיצאו", "בקורדקיסון", "בשבת", "בבירי", "ולעזה", "עליהן", "המדינה", "ואמרו", "מימינו", "לא", "ראינו", "כך", "ושמטום", "ונתנום", "לעבדיהן", "ולא", "רצו", "לומר", "להן", "מותרין", "אתם"]
def paragraph5 : List String := ["ויושבין", "על", "ספסלי", "נכרים", "בשבת", "ואינן", "יושבין", "על", "ספסלי", "נכרים", "בשבת", "בעכו", "ומעשה", "בר\"ש", "בן", "גמליאל", "שישב", "על", "ספסלי", "נכרים", "בשבת", "בעכו", "ולעזה", "עליו", "כל", "המדינה", "אמרו", "מימינו", "לא", "ראינו", "כך", "נשמט", "על", "גבי", "קרקע", "ולא", "רצה", "לומר", "להן", "מותרין", "אתם", "בני", "מדינת", "הים", "נמי", "כיון", "דלא", "שכיחי", "רבנן", "גבייהו", "ככותים", "דמו"]
def paragraph6 : List String := ["בשלמא", "ספסלי", "נכרים", "משום", "דמחזי", "כמקח", "וממכר", "בקורדקיסון", "נמי", "דילמא", "משתלפין", "ואתי", "לאיתויינהו", "ארבע", "אמות", "ברשות", "הרבים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev refrains (lawPermits townForbids : Bool) := lawPermits && townForbids

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 14).take 1 = ["גמליאל"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 30).take 6 = ["ולא", "רצו", "לומר", "להן", "מותרין", "אתם"]) ∧
    (refrains p t = true ↔ p = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (c d : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 97).take 8 = ["דילמא", "משתלפין", "ואתי", "לאיתויינהו", "ארבע", "אמות", "ברשות", "הרבים"]) ∧
    (c = 4 → d < c → d ≤ 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BiriSlippersRestraint
