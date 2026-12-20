import VerifiedTalmud.Catalog
/-! 91a:3. Under the proposed reconstruction of Rabbi Shimon’s dispute, count remaining real estate in dinars above the two obligations. The objection about movable property has already narrowed the question. The inclusive count is unchanged. The stricter test changes at the first free dinar. This tests the proposed reading before the wording objection. -/
namespace Talmud.WhichDinarIsSurplus
open Catalog

def words : List String := ["אלא", "הכא", "בדינר", "משעבדי", "קמיפלגי", "מר", "סבר", "מבני", "חורין", "אין", "ממשעבדי", "לא", "ומר", "סבר", "אפי'", "ממשעבדי"]
def context91ap2 : List String := ["ומי", "מצית", "אמרת", "הכי", "והתנן", "ר\"ש", "אומר", "אפי'", "יש", "שם", "נכסים", "שאין", "להם", "אחריות", "אינן", "כלום", "עד", "שיהא", "שם", "נכסים", "שיש", "להן", "אחריות", "יתר", "על", "ב'", "כתובות", "דינר"]
def context91ap4 : List String := ["אי", "הכי", "ר\"ש", "אומר", "אם", "יש", "שם", "מותר", "דינר", "כיון", "שיש", "שם", "מותר", "דינר", "מיבעי", "ליה"]


def qualifies (allowLien : Bool) (free pledged : Nat) :=
  1 ≤ free + if allowLien then pledged else 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context91ap2.drop 5).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem disagreement (f p : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context91ap2.drop 23).take 5 = ["יתר", "על", "ב'", "כתובות", "דינר"] ∧
     (words.drop 2).take 3 = ["בדינר", "משעבדי", "קמיפלגי"] ∧
     (words.drop 7).take 5 = ["מבני", "חורין", "אין", "ממשעבדי", "לא"]) ∧
    ((qualifies true f p ∧ ¬ qualifies false f p) ↔ f = 0 ∧ 0 < p) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies] <;> omega

theorem reallocation (f p : Nat) :
    ((context91ap4.drop 4).take 5 = ["אם", "יש", "שם", "מותר", "דינר"] ∧
     (words.drop 12).take 4 = ["ומר", "סבר", "אפי'", "ממשעבדי"]) ∧
    ((qualifies true f (p+1) ↔ qualifies true (f+1) p) ∧ ((¬ qualifies false f (p+1) ∧ qualifies false (f+1) p) ↔ f = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies] <;> omega

end Talmud.WhichDinarIsSurplus
