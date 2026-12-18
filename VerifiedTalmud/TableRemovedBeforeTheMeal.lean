import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 115b:9–10. The table is removed so that children will ask; once Abaye asked why it was removed before they ate, the question had been asked and need not be recited. The first flag is that someone asked; the second marks the seder night. Plain Rabba is taken to be Rabba bar Naḥmani, Abaye’s teacher. Read as “poor man’s bread”, just as a poor man’s way is with a broken piece, the matza is eaten broken. The first flag is likeness to the poor; the second that it is the matza. -/
namespace Talmud.TableRemovedBeforeTheMeal
open Catalog

def paragraph9 : List String := ["למה", "עוקרין", "את", "השולחן", "אמרי", "דבי", "ר'", "ינאי", "כדי", "שיכירו", "תינוקות", "וישאלו", "אביי", "הוה", "יתיב", "קמיה", "דרבה", "חזא", "דקא", "מדלי", "תכא", "מקמיה", "אמר", "להו", "עדיין", "לא", "קא", "אכלינן", "אתו", "קא", "מעקרי", "תכא", "מיקמן", "אמר", "ליה", "רבה", "פטרתן", "מלומר", "מה", "נשתנה:"]
def paragraph10 : List String := ["אמר", "שמואל", "(דברים", "טז,", "ג)", "לחם", "עוני", "(כתיב)", "לחם", "שעונין", "עליו", "דברים", "תניא", "נמי", "הכי", "לחם", "עוני", "לחם", "שעונין", "עליו", "דברים", "הרבה", "דבר", "אחר", "לחם", "עוני", "עני", "כתיב", "מה", "עני", "שדרכו", "בפרוסה"]

def words : List String := paragraph9 ++ paragraph10
abbrev needRecite (someoneAsked night : Bool) := night && !someoneAsked
abbrev usesBroken (likePoor isMatzah : Bool) := likePoor && isMatzah

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 5 = ["אביי", "הוה", "יתיב", "קמיה", "דרבה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 33).take 3 = ["אמר", "ליה", "רבה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 40).take 2 = ["אמר", "שמואל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((paragraph9.drop 5).take 3 = ["דבי", "ר'", "ינאי"]) else
  false

theorem textualCase (n : Bool) :
    (participant «rabbi-yannai» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 6 = ["אמר", "ליה", "רבה", "פטרתן", "מלומר", "מה"]) ∧
    (needRecite true n = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (m : Bool) :
    (participant «rabbi-yannai» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 68).take 4 = ["מה", "עני", "שדרכו", "בפרוסה"]) ∧
    (usesBroken true m = m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TableRemovedBeforeTheMeal
