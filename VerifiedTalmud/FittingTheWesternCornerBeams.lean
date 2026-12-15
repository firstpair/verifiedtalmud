import VerifiedTalmud.Catalog
/-! 98b:3–5. Use one common unit for both thicknesses. Assume the original allowance covers the full base thickness. Apply the calculation at any level where thickness is no greater than the base. This is a geometric model of the reply. -/
namespace Talmud.FittingTheWesternCornerBeams
open Catalog

def paragraph3 : List String := ["והכתיב", "תמים", "ההוא", "דליתו", "שלמין", "ולא", "ליתו", "דניסרא", "ואידך", "נמי", "הכתיב", "יחדיו", "ההוא", "דלא", "לישלחופינהו", "מהדדי"]
def paragraph4 : List String := ["בשלמא", "למ\"ד", "כשם", "שמלמטן", "עוביין", "אמה", "כך", "מלמעלן", "עוביין", "אמה", "היינו", "דכתיב", "(שמות", "כו,", "כב)", "ולירכתי", "המשכן", "ימה", "תעשה", "ששה", "קרשים", "ושני", "קרשים", "תעשה", "למקצעות", "דאתי", "פותיא", "דהני", "ממלי", "ליה", "לסומכא", "דהני", "אלא", "למ\"ד", "מלמטן", "עוביין", "אמה", "מלמעלן", "כלין", "והולכין", "עד", "כאצבע", "האי", "עייל", "והאי", "נפיק", "דשפי", "להו", "כי", "טורין:"]
def paragraph5 : List String := ["(שמות", "כו,", "כח)", "והבריח", "התיכון", "בתוך", "הקרשים", "תנא", "בנס", "היה", "עומד"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev excess (base top : Nat) := base - top
abbrev adjusted (base top : Nat) := base - excess base top

theorem textualCase (b t : Nat) :
    ((words.drop 18).take 8 = ["כשם", "שמלמטן", "עוביין", "אמה", "כך", "מלמעלן", "עוביין", "אמה"] ∧
     (words.drop 58).take 4 = ["האי", "עייל", "והאי", "נפיק"]) ∧
    ((excess b t > 0 ↔ t < b) ∧ excess b b = 0) := by
  refine ⟨by decide, ?_⟩
  unfold excess
  omega

theorem consequence (b t : Nat) :
    ((words.drop 53).take 5 = ["מלמעלן", "כלין", "והולכין", "עד", "כאצבע"] ∧
     (words.drop 62).take 4 = ["דשפי", "להו", "כי", "טורין:"]) ∧
    (t ≤ b → adjusted b t = t) := by
  refine ⟨by decide, ?_⟩
  unfold adjusted excess
  omega

end Talmud.FittingTheWesternCornerBeams
