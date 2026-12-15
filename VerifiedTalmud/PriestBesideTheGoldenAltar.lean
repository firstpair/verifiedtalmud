import VerifiedTalmud.Catalog
/-! 58b:6–7. The first flag marks the Yom Kippur rite, the second the bull for an unwitting communal sin. On Yom Kippur the High Priest stands between the altar and the curtain. The flags are as before. The altar is before the Lord but the priest is not, so he stands on the outer side of the altar. -/
namespace Talmud.PriestBesideTheGoldenAltar
open Catalog

def paragraph6 : List String := ["תניא", "אידך", "לפני", "ה'", "מה", "תלמוד", "לומר", "אמר", "רבי", "נחמיה", "לפי", "שמצינו", "בפר", "ושעיר", "של", "יום", "הכפורים", "שכהן", "עומד", "לפנים", "מן", "המזבח", "ומזה", "על", "הפרוכת", "בשעה", "שהוא", "מזה", "יכול", "אף", "זה", "כן"]
def paragraph7 : List String := ["תלמוד", "לומר", "(ויקרא", "ד,", "ז)", "מזבח", "קטרת", "הסמים", "לפני", "ה'", "אשר", "באהל", "מועד", "מזבח", "לפני", "ה'", "ואין", "כהן", "לפני", "ה'", "הא", "כיצד", "עומד", "חוץ", "למזבח", "ומזה"]

def words : List String := paragraph6 ++ paragraph7
abbrev insideAltar (yomKippur communalBull : Bool) : Bool := yomKippur && !communalBull

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 8).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 17).take 5 = ["שכהן", "עומד", "לפנים", "מן", "המזבח"]) ∧
    (insideAltar y false = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 54).take 4 = ["עומד", "חוץ", "למזבח", "ומזה"]) ∧
    (insideAltar y true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.PriestBesideTheGoldenAltar
