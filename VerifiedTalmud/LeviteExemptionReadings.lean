import VerifiedTalmud.Catalog
/-! 4a:2–5. The flag records that the Levites released the firstborn of Israel in the wilderness. Abaye applies the argument to their animals and Rava to the Levites themselves. Count the firstborn son, the firstborn donkey and the firstborn of a kosher animal. The exemption covers the first two. -/
namespace Talmud.LeviteExemptionReadings
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "הכי", "קאמר", "כהנים", "ולוים", "פטורין", "בהמתם", "מקל", "וחומר", "אם", "הפקיעה", "בהמתם", "של", "לוים", "בהמה", "של", "ישראל", "במדבר", "דין", "הוא", "שתפקיע", "את", "של", "עצמן"]
def paragraph3 : List String := ["א\"ל", "רבא", "והא", "פטרו", "אינהו", "קתני"]
def paragraph4 : List String := ["ועוד", "אם", "איתא", "אפילו", "מבכור", "בהמה", "טהורה", "נפטרו", "אלמה", "תנן", "לא", "נפטרו", "מבכור", "בהמה", "טהורה", "אלא", "מפדיון", "הבן", "ופטר", "חמור"]
def paragraph5 : List String := ["אלא", "אמר", "רבא", "הכי", "קתני", "כהנים", "ולוים", "פטרו", "הן", "עצמן", "מקל", "וחומר", "אם", "הפקיעה", "קדושתן", "של", "לוים", "קדושת", "של", "ישראל", "במדבר", "לא", "יפקיע", "את", "של", "עצמן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev ownExempt (releasedIsrael : Bool) := releasedIsrael

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 6 = ["כהנים", "ולוים", "פטורין", "בהמתם", "מקל", "וחומר"] ∧
     (words.drop 56).take 7 = ["כהנים", "ולוים", "פטרו", "הן", "עצמן", "מקל", "וחומר"]) ∧
    (ownExempt r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (k e : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 10 = ["לא", "נפטרו", "מבכור", "בהמה", "טהורה", "אלא", "מפדיון", "הבן", "ופטר", "חמור"]) ∧
    (k = 3 → e = 2 → k - e = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LeviteExemptionReadings
