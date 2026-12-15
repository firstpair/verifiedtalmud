import VerifiedTalmud.Catalog
/-! 8a:10–11. The inputs count the ways Syria is like Eretz Yisrael and like abroad: three each, among them that selling a slave to Syria is like selling him abroad. The first flag marks Syria, the second a land outside Eretz Yisrael. Unlike the rest of abroad, one may enter Syria and remain pure. -/
namespace Talmud.SyriaBetweenTheLandAndAbroad
open Catalog

def paragraph10 : List String := ["ת\"ר", "בשלשה", "דרכים", "שוותה", "סוריא", "לארץ", "ישראל", "ובשלשה", "לחו\"ל:", "סימן", "ע\"ב", "ב\"ר", "ר\"ק:", "עפרה", "טמא", "כחו\"ל", "והמוכר", "עבדו", "לסוריא", "כמוכר", "בחו\"ל", "והמביא", "גט", "מסוריא", "כמביא", "מחו\"ל"]
def paragraph11 : List String := ["ובשלשה", "לא\"י", "חייבת", "במעשר", "ובשביעי'", "כא\"י", "והרוצה", "ליכנס", "לה", "בטהרה", "נכנס", "והקונה", "שדה", "בסוריא"]

def words : List String := paragraph10 ++ paragraph11
abbrev ways (likeLand likeAbroad : Nat) : Nat := likeLand + likeAbroad
abbrev enterInPurity (isSyria abroad : Bool) : Bool := isSyria || !abroad

theorem textualCase  :
    ((words.drop 16).take 4 = ["והמוכר", "עבדו", "לסוריא", "כמוכר"]) ∧
    (ways 3 3 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 32).take 5 = ["והרוצה", "ליכנס", "לה", "בטהרה", "נכנס"]) ∧
    (enterInPurity true a = true ∧ enterInPurity false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SyriaBetweenTheLandAndAbroad
