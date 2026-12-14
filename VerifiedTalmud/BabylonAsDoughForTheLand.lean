import VerifiedTalmud.Catalog
/-! 71a:5–6. Count each planned statement once. The teacher is called Rabbi Pinḥas here; he is not linked because the identification is unsettled. Give each region a rank of purity of lineage. The statement places other lands below the Land of Israel and the Land of Israel below Babylonia; transitivity is assumed. -/
namespace Talmud.BabylonAsDoughForTheLand
open Catalog

def paragraph5 : List String := ["בימי", "רבי", "פנחס", "בקשו", "לעשות", "בבל", "עיסה", "לארץ", "ישראל", "אמר", "להם", "לעבדיו", "כשאני", "אומר", "שני", "דברים", "בבית", "המדרש", "טלוני", "בעריסה", "ורוצו", "כי", "עייל", "אמר", "להם", "אין", "שחיטה", "לעוף", "מן", "התורה"]
def paragraph6 : List String := ["אדיתבי", "וקמעייני", "בה", "אמר", "להו", "כל", "ארצות", "עיסה", "לארץ", "ישראל", "וארץ", "ישראל", "עיסה", "לבבל", "נטלוהו", "בעריסה", "ורצו", "רצו", "אחריו", "ולא", "הגיעוהו", "ישבו", "ובדקו", "עד", "שהגיעו", "לסכנה", "ופירשו"]

def words : List String := paragraph5 ++ paragraph6


theorem textualCase (a b : Nat) :
    ((words.drop 12).take 9 = ["כשאני", "אומר", "שני", "דברים", "בבית", "המדרש", "טלוני", "בעריסה", "ורוצו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (lands israel babylon : Nat) :
    ((words.drop 35).take 9 = ["כל", "ארצות", "עיסה", "לארץ", "ישראל", "וארץ", "ישראל", "עיסה", "לבבל"]) ∧
    (lands < israel → israel < babylon → lands < babylon) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BabylonAsDoughForTheLand
