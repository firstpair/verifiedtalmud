import VerifiedTalmud.Catalog
/-! 63a:13–14. The first flag marks Rabbi Shimon’s view, the second that the loaves were designated for the oven. They are fit whether baked in the Temple courtyard or in Beit Pagei, so on his view the oven consecrates only by designation. ר' שמעון in the mishna is taken as Rabbi Shimon bar Yoḥai. Rava reads the baraita as speaking of one who consecrated the loaves for the oven: with that designation they are consecrated on every view. -/
namespace Talmud.ConsecratedForTheOven
open Catalog

def paragraph13 : List String := ["ומי", "אית", "ליה", "לר'", "שמעון", "האי", "סברא", "והתנן", "ר'", "שמעון", "אומר", "לעולם", "הוי", "רגיל", "לומר", "שתי", "הלחם", "ולחם", "הפנים", "כשרות", "בעזרה", "וכשרות", "בבית", "פאגי"]
def paragraph14 : List String := ["אמר", "רבא", "אימא", "שיהא", "הקדישן", "לשום", "תנור:"]

def words : List String := paragraph13 ++ paragraph14
abbrev ovenConsecrates (shimonView designatedForOven : Bool) : Bool := !shimonView || designatedForOven

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["שמעון"]) else
  if p = «rava» then decide ((words.drop 25).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 9 = ["שתי", "הלחם", "ולחם", "הפנים", "כשרות", "בעזרה", "וכשרות", "בבית", "פאגי"]) ∧
    (ovenConsecrates true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 4 = ["אימא", "שיהא", "הקדישן", "לשום"]) ∧
    (ovenConsecrates s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConsecratedForTheOven
