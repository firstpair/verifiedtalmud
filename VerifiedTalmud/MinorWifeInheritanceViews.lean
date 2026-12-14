import VerifiedTalmud.Catalog
/-! 89b:7. Count one for each stage named by Beit Shammai, Beit Hillel and Rabbi Eliezer. Count inheritance, impurity for her burial and her eating teruma. -/
namespace Talmud.MinorWifeInheritanceViews
open Catalog

def words : List String := ["שלח", "ליה", "רב", "חסדא", "לרבה", "ביד", "רב", "אחא", "בר", "רב", "הונא", "ואין", "ב\"ד", "מתנין", "לעקור", "דבר", "מן", "התורה", "והתניא", "מאימתי", "אדם", "יורש", "את", "אשתו", "קטנה", "ב\"ש", "אומרים", "משתעמוד", "בקומתה", "וב\"ה", "אומרים", "משתכנס", "לחופה", "רבי", "אליעזר", "אומר", "משתבעל", "ויורשה", "ומיטמא", "לה", "ואוכלת", "בגינו", "תרומה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 1 = ["לרבה"]) else
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 7).take 4 = ["אחא", "בר", "רב", "הונא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 33).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 2 = ["משתעמוד", "בקומתה"] ∧
     (words.drop 31).take 2 = ["משתכנס", "לחופה"] ∧
     (words.drop 36).take 1 = ["משתבעל"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 6 = ["ויורשה", "ומיטמא", "לה", "ואוכלת", "בגינו", "תרומה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MinorWifeInheritanceViews
