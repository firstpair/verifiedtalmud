import VerifiedTalmud.Catalog
/-! 95a:7–8. A true flag says the law follows Rabbi Yehuda, who forbids the wife after the transgression. A verse that cannot apply to burning is applied to prohibition. -/
namespace Talmud.MotherInLawProhibition
open Catalog

def paragraph7 : List String := ["אמר", "רבי", "אמי", "אמר", "ריש", "לקיש", "מאי", "טעמא", "דרבי", "יהודה", "דכתיב", "(ויקרא", "כ,", "יד)", "באש", "ישרפו", "אותו", "ואתהן", "וכי", "כל", "הבית", "כולו", "בשרפה", "אם", "אינו", "ענין", "לשרפה", "תנהו", "ענין", "לאיסורא"]
def paragraph8 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "הלכה", "כרבי", "יהודה", "ההוא", "דעבד", "איסורא", "בחמתיה", "אתייה", "רב", "יהודה", "נגדיה", "אמר", "ליה", "אי", "לאו", "דאמר", "שמואל", "אין", "הלכה", "כרבי", "יהודה", "אסריתה", "עלך", "איסורא", "דעלם:"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbidsWife (followYehudah : Bool) := followYehudah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 1 = ["אמי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 1 = ["לקיש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["דרבי", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 30).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 1 = ["שמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 35).take 4 = ["אין", "הלכה", "כרבי", "יהודה"]) ∧
    (forbidsWife f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (burning prohibition : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 7 = ["אם", "אינו", "ענין", "לשרפה", "תנהו", "ענין", "לאיסורא"]) ∧
    ((burning || prohibition) = true → burning = false → prohibition = true) := by
  refine ⟨by decide, ?_⟩
  cases burning <;> cases prohibition <;> decide

end Talmud.MotherInLawProhibition
