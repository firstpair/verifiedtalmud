import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28a:17–19. The first flag marks that his fate has been handed over, the second that he is the angel’s friend; once the fate is handed over the friendship no longer counts. ר"נ is read as Rav Naḥman, as the English has it. The first flag marks a gentle death, the second a great fear of the Angel of Death; Rav Naḥman says that despite the gentleness he would not return, because the fear is great. -/
namespace Talmud.AngelHeedsNoMore
open Catalog

def paragraph17 : List String := ["רב", "שעורים", "אחוה", "דרבא", "הוה", "יתיב", "קמיה", "דרבא", "חזייה", "דהוה", "קא", "מנמנם", "א\"ל", "לימא", "ליה", "מר", "דלא", "לצערן", "א\"ל", "מר", "לאו", "שושביניה", "הוא", "א\"ל", "כיון", "דאימסר", "מזלא", "לא", "אשגח", "בי", "א\"ל", "ליתחזי", "לי", "מר", "איתחזי", "ליה", "א\"ל", "הוה", "ליה", "למר", "צערא", "א\"ל", "כי", "ריבדא", "דכוסילתא"]
def paragraph18 : List String := ["רבא", "הוה", "יתיב", "קמיה", "דר\"נ", "חזייה", "דקא", "מנמנם", "א\"ל", "לימא", "ליה", "מר", "דלא", "לצערן", "א\"ל", "מר", "לאו", "אדם", "חשוב", "הוא", "א\"ל", "מאן", "חשיב", "מאן", "ספין", "מאן", "רקיע"]
def paragraph19 : List String := ["א\"ל", "ליתחזי", "לי", "מר", "אתחזי", "ליה", "א\"ל", "ה\"ל", "למר", "צערא", "א\"ל", "כמישחל", "בניתא", "מחלבא", "ואי", "אמר", "לי", "הקב\"ה", "זיל", "בההוא", "עלמא", "כד", "הוית", "לא", "בעינא", "דנפיש", "בעיתותיה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev angelHeeds (fateHandedOver friend : Bool) := friend && !fateHandedOver
abbrev wouldReturn (deathGentle fearGreat : Bool) := deathGentle && !fearGreat

def inPassage (p : Person) : Bool :=
  if p = «rav-seorim» then decide ((words.drop 0).take 4 = ["רב", "שעורים", "אחוה", "דרבא"]) else
  if p = «rava» then decide ((words.drop 45).take 3 = ["רבא", "הוה", "יתיב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 48).take 2 = ["קמיה", "דר\"נ"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-seorim» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 24).take 6 = ["כיון", "דאימסר", "מזלא", "לא", "אשגח", "בי"]) ∧
    (angelHeeds true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-seorim» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 83).take 3 = ["כמישחל", "בניתא", "מחלבא"]) ∧
    (wouldReturn g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AngelHeedsNoMore
