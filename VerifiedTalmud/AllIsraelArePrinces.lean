import VerifiedTalmud.Catalog
/-! 113b:13–14. Because it is food for ravens: what is fit for some people counts for all. The flags mark that fitness and his view. רשב"ג in this mishna (Shabbat 126b) is taken as Rabban Shimon ben Gamliel II. Princes may, as it is their weekday custom; Rabbi Shimon says all Israel are princes. Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.AllIsraelArePrinces
open Catalog

def paragraph13 : List String := ["רשב\"ג", "דתנן", "לא", "את", "הלוף", "ולא", "את", "החרדל", "רשב\"ג", "מתיר", "בלוף", "מפני", "שהוא", "מאכל", "לעורבין"]
def paragraph14 : List String := ["רבי", "שמעון", "דתנן", "בני", "מלכים", "סכין", "שמן", "וורד", "על", "גבי", "מכותיהן", "בשבת", "שכן", "דרכן", "לסוך", "בחול", "ר'", "שמעון", "אומר", "כל", "ישראל", "בני", "מלכים", "הן"]

def words : List String := paragraph13 ++ paragraph14
abbrev movable (fitForSome rsbgView : Bool) : Bool := fitForSome && rsbgView
abbrev mayAnoint (prince shimonView : Bool) : Bool := prince || shimonView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 1 = ["רשב\"ג"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["מתיר", "בלוף", "מפני", "שהוא", "מאכל", "לעורבין"]) ∧
    (movable true r = r ∧ movable false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 34).take 5 = ["כל", "ישראל", "בני", "מלכים", "הן"]) ∧
    (mayAnoint true s = true ∧ mayAnoint false true = true ∧ mayAnoint false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AllIsraelArePrinces
