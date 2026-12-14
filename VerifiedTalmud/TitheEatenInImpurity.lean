import VerifiedTalmud.Catalog
/-! 19b:3–4. The flags mark that tithe and eater are pure and that he eats inside the wall. The latter clause speaks of pure tithe eaten outside the wall; the first of impure tithe or an impure eater inside Jerusalem. The flags mark an impure eater and impure produce. ר"ש in a baraita is taken as Rabbi Shimon bar Yoḥai; he reads the verse of either impurity. -/
namespace Talmud.TitheEatenInImpurity
open Catalog

def paragraph3 : List String := ["קדשי", "קדשים", "וכו':", "תנינא", "חדא", "זימנא", "מעשר", "שני", "והקדש", "שלא", "נפדו", "אמר", "רבי", "יוסי", "בר", "חנינא", "סיפא", "במעשר", "שני", "טהור", "וגברא", "טהור", "דקא", "אכיל", "חוץ", "לחומה", "רישא", "במעשר", "שני", "טמא", "וגברא", "טמא", "וקא", "אכיל", "ליה", "בירושלים"]
def paragraph4 : List String := ["ומנ\"ל", "דמחייב", "עליה", "משום", "טומאה", "דתניא", "ר\"ש", "אומר", "(דברים", "כו,", "יד)", "לא", "בערתי", "ממנו", "בטמא", "בין", "שאני", "טמא", "והוא", "טהור", "בין", "שאני", "טהור", "והוא", "טמא", "והיכן", "מוזהר", "על", "אכילה", "איני", "יודע"]

def words : List String := paragraph3 ++ paragraph4
abbrev seifaCase (pure insideWall : Bool) : Bool := pure && !insideWall
abbrev barred (manImpure produceImpure : Bool) : Bool := manImpure || produceImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 11).take 5 = ["אמר", "רבי", "יוסי", "בר", "חנינא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 41).take 3 = ["דתניא", "ר\"ש", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 10 = ["סיפא", "במעשר", "שני", "טהור", "וגברא", "טהור", "דקא", "אכיל", "חוץ", "לחומה"]) ∧
    (seifaCase true false = true ∧ seifaCase p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 51).take 10 = ["בין", "שאני", "טמא", "והוא", "טהור", "בין", "שאני", "טהור", "והוא", "טמא"]) ∧
    (barred m true = true ∧ barred true p = true ∧ barred false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.TitheEatenInImpurity
