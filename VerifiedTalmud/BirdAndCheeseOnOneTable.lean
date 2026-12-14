import VerifiedTalmud.Catalog
/-! 104b:6–8. The first flag marks Beit Shammai’s view, the second a table one eats at. Beit Shammai: it may be placed but not eaten; Beit Hillel: it may neither be placed nor eaten. Rabbi Yosei calls this a leniency of Beit Shammai and a stringency of Beit Hillel. The flags are as above. The rule concerns the table one eats at; on a serving table one may put them side by side on either view. -/
namespace Talmud.BirdAndCheeseOnOneTable
open Catalog

def paragraph6 : List String := ["מתני׳", "העוף", "עולה", "עם", "הגבינה", "על", "השולחן", "ואינו", "נאכל", "דברי", "ב\"ש", "וב\"ה", "אומרים", "לא", "עולה", "ולא", "נאכל", "א\"ר", "יוסי", "זו", "מקולי", "ב\"ש", "ומחומרי", "ב\"ה"]
def paragraph7 : List String := ["באיזה", "שולחן", "אמרו", "בשולחן", "שאוכל", "עליו", "אבל", "בשולחן", "שסודר", "עליו", "את", "התבשיל", "נותן", "זה", "בצד", "זה", "ואינו", "חושש:"]
def paragraph8 : List String := ["גמ׳", "רבי", "יוסי", "היינו", "ת\"ק", "וכ\"ת", "אכילה", "גופה", "איכא", "בינייהו", "דקאמר", "ת\"ק", "בהעלאה", "קא", "מיפלגי", "באכילה", "לא", "פליגי", "ואמר", "ליה", "רבי", "יוסי", "אכילה", "גופה", "מקולי", "בית", "שמאי", "ומחומרי", "ב\"ה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayPlace (shammai eatingTable : Bool) := shammai || !eatingTable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 43).take 3 = ["רבי", "יוסי", "היינו"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 8 = ["העוף", "עולה", "עם", "הגבינה", "על", "השולחן", "ואינו", "נאכל"]) ∧
    (mayPlace true true = true ∧ mayPlace false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 31).take 11 = ["בשולחן", "שסודר", "עליו", "את", "התבשיל", "נותן", "זה", "בצד", "זה", "ואינו", "חושש:"]) ∧
    (mayPlace s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BirdAndCheeseOnOneTable
