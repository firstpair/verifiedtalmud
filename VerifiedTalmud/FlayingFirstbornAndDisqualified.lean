import VerifiedTalmud.Catalog
/-! 24a:18–21. The first flag marks a blemished firstborn, the second the view of Beit Shammai. For Beit Shammai the firstborn keeps its sanctity even when blemished. The first flag marks that the blood of the unblemished sin offering was sprinkled, the second that the redeemed blemished animal was slaughtered before that, the third the view of Rabbi Elazar son of Rabbi Shimon. He forbids its meat even from the pot. -/
namespace Talmud.FlayingFirstbornAndDisqualified
open Catalog

def paragraph18 : List String := ["אמר", "רב", "חסדא", "בית", "שמאי", "היא", "דאמר", "בכור", "בקדושתיה", "קאי", "דתנן", "ב\"ש", "אומר", "לא", "ימנה", "ישראל", "עם", "הכהן", "על", "הבכור"]
def paragraph19 : List String := ["פסולי", "המוקדשין", "מאן", "תנא", "אמר", "רב", "חסדא", "ר'", "אלעזר", "בר\"ש", "היא", "דתניא", "היו", "לפניו", "שתי", "חטאות", "אחת", "תמימה", "ואחת", "בעלת", "מום", "תמימה", "תקרב", "בעלת", "מום", "תפדה"]
def paragraph20 : List String := ["נשחטה", "בעלת", "מום", "עד", "שלא", "נזרק", "דמה", "של", "תמימה", "מותרת", "משנזרק", "דמה", "של", "תמימה", "אסורה"]
def paragraph21 : List String := ["רבי", "אלעזר", "בר\"ש", "אמר", "אפילו", "בשר", "בעלת", "מום", "בקדירה", "ונזרק", "דמה", "של", "תמימה", "יוצא", "לבית", "השריפה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev firstbornHoly (blemished byShammai : Bool) := !blemished || byShammai
abbrev meatBurned (bloodSprinkled slaughteredBefore byElazar : Bool) := bloodSprinkled && (!slaughteredBefore || byElazar)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 61).take 4 = ["רבי", "אלעזר", "בר\"ש", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 7).take 3 = ["בכור", "בקדושתיה", "קאי"]) ∧
    (firstbornHoly true s = s ∧ firstbornHoly false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 74).take 3 = ["יוצא", "לבית", "השריפה"]) ∧
    (meatBurned true true e = e ∧ meatBurned false s e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.FlayingFirstbornAndDisqualified
