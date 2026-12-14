import VerifiedTalmud.Catalog
/-! 108a:3–4. The flags record that the skin of a bird counts as skin and that it is repulsive. In this version Abaye says it is skin and Scripture included it. The same flags; the skin is full of holes and one might have thought it repulsive for the altar. -/
namespace Talmud.SkinOfTheBird
open Catalog

def paragraph3 : List String := ["מיתיבי", "רבי", "זירא", "(ויקרא", "א,", "יז)", "בכנפיו", "להכשיר", "את", "העור", "ואי", "ס\"ד", "עור", "הוא", "היכי", "מרבי", "ליה", "קרא", "א\"ל", "אביי", "עור", "הוא", "ורחמנא", "רבייה"]
def paragraph4 : List String := ["איכא", "דאמרי", "א\"ר", "זירא", "אף", "אנן", "נמי", "תנינא", "בכנפיו", "לרבות", "את", "העור", "אי", "אמרת", "בשלמא", "עור", "הוא", "היינו", "דאיצטריך", "קרא", "לרבוייה", "אלא", "אי", "אמרת", "לאו", "עור", "הוא", "אמאי", "איצטריך", "קרא", "לרבוייה", "אמר", "ליה", "אביי", "לעולם", "אימא", "לך", "לאו", "עור", "הוא", "ואיצטריך", "סד\"א", "כיון", "דאית", "ביה", "פירצי", "פירצי", "מאיס", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4
abbrev verseNeeded (countsAsSkin repulsive : Bool) := countsAsSkin || repulsive

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «abaye» then decide ((words.drop 19).take 2 = ["אביי", "עור"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 4 = ["עור", "הוא", "ורחמנא", "רבייה"]) ∧
    (verseNeeded true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 66).take 6 = ["כיון", "דאית", "ביה", "פירצי", "פירצי", "מאיס"]) ∧
    (verseNeeded false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SkinOfTheBird
