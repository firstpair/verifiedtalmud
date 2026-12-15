import VerifiedTalmud.Catalog
/-! 8b:3–5. Code 0 is the king, 1 the congregation of Israel, 2 the nations. Israel enters judgment before the nations. The king enters judgment first, as “the cause of His servant and the cause of His people”; either because a king should not wait outside, or before the divine anger grows. -/
namespace Talmud.KingBeforeCongregationInJudgment
open Catalog

def paragraph3 : List String := ["תניא", "אידך", "כי", "חק", "לישראל", "הוא", "אין", "לי", "אלא", "לישראל", "לאומות", "העולם", "מנין", "ת\"ל", "משפט", "לאלהי", "יעקב", "א\"כ", "מה", "ת\"ל", "כי", "חק", "לישראל", "מלמד", "שישראל", "נכנסין", "תחילה", "לדין"]
def paragraph4 : List String := ["כדרב", "חסדא", "דאמר", "רב", "חסדא", "מלך", "וציבור", "מלך", "נכנס", "תחילה", "לדין", "שנאמר", "(מלכים", "א", "ח,", "נט)", "משפט", "עבדו", "ומשפט", "עמו"]
def paragraph5 : List String := ["מאי", "טעמא", "אי", "בעית", "אימא", "לאו", "אורח", "ארעא", "למיקם", "מלכא", "אבראי", "ואיבעית", "אימא", "מקמי", "דליפוש", "חרון", "אף:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev entersBefore (x y : Nat) : Bool := decide (x < y)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 28).take 2 = ["כדרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 23).take 5 = ["מלמד", "שישראל", "נכנסין", "תחילה", "לדין"]) ∧
    (entersBefore 1 2 = true ∧ entersBefore 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 33).take 6 = ["מלך", "וציבור", "מלך", "נכנס", "תחילה", "לדין"]) ∧
    (entersBefore 0 1 = true ∧ entersBefore 0 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingBeforeCongregationInJudgment
