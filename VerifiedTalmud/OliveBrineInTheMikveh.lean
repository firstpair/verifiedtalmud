import VerifiedTalmud.Catalog
/-! 144b:9–11. Abaye: Rabbi Yaakov’s, who counts the brine as a liquid that cannot form a mikveh, so a change of color disqualifies. Rabbi Yaakov of the baraita is linked to rabbi-yaakov-b-qorshai. Because the brine is something from which a mikveh cannot be made, and such a thing disqualifies by changing the color. -/
namespace Talmud.OliveBrineInTheMikveh
open Catalog

def paragraph9 : List String := ["תנן", "התם", "נפל", "לתוכו", "יין", "או", "חומץ", "ומוחל", "ושינה", "מראיו", "פסול", "מאן", "תנא", "דמוחל", "משקה", "הוא", "אמר", "אביי", "רבי", "יעקב", "היא", "דתניא", "ר'", "יעקב", "אומר", "מוחל", "הרי", "הוא", "כמשקה", "ומה", "טעם", "אמרו", "מוחל", "היוצא", "בתחלה", "טהור", "לפי", "שאינו", "רוצה", "בקיומו"]
def paragraph10 : List String := ["ר\"ש", "אומר", "מוחל", "אינו", "כמשקה", "ומה", "טעם", "אמרו", "מוחל", "היוצא", "מעיקול", "בית", "הבד", "טמא", "לפי", "שאי", "אפשר", "לו", "בלא", "ציחצוחי", "שמן"]
def paragraph11 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאתי", "בתר", "איצצתא", "רבא", "אמר", "משום", "דהוי", "דבר", "שאין", "עושין", "הימנו", "מקוה", "ופוסל", "את", "המקוה", "בשינוי", "מראה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev disqualifies (cannotFormMikveh changesColor : Bool) := cannotFormMikveh && changesColor

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 16).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 18).take 2 = ["רבי", "יעקב"]) else
  if p = «rava» then decide ((words.drop 68).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 5 = ["אמר", "אביי", "רבי", "יעקב", "היא"]) ∧
    (disqualifies true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 68).take 9 = ["רבא", "אמר", "משום", "דהוי", "דבר", "שאין", "עושין", "הימנו", "מקוה"]) ∧
    (disqualifies m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OliveBrineInTheMikveh
