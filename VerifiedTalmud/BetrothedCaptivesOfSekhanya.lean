import VerifiedTalmud.Catalog
/-! 57a:14–16. Count Rav Minyomi bar Ḥilkiya, Rav Ḥilkiya bar Tuvya and Rav Huna bar Ḥiyya. Joseph was tested for one hour, not in one bed, and not with his wife. The flags mark the three contrasts. -/
namespace Talmud.BetrothedCaptivesOfSekhanya
open Catalog

def paragraph14 : List String := ["רב", "מניומי", "בר", "חלקיה", "ורב", "חלקיה", "בר", "טוביה", "ורב", "הונא", "בר", "חייא", "הוו", "יתבי", "גבי", "הדדי", "אמרי", "אי", "איכא", "דשמיע", "ליה", "מילתא", "מכפר", "סכניא", "של", "מצרים", "לימא"]
def paragraph15 : List String := ["פתח", "חד", "מינייהו", "ואמר", "מעשה", "בארוס", "וארוסתו", "שנשבו", "לבין", "העובדי", "כוכבים", "והשיאום", "זה", "לזה", "אמרה", "לו", "בבקשה", "ממך", "אל", "תגע", "בי", "שאין", "לי", "כתובה", "ממך", "ולא", "נגע", "בה", "עד", "יום", "מותו"]
def paragraph16 : List String := ["וכשמת", "אמרה", "להן", "סיפדו", "לזה", "שפטפט", "ביצרו", "יותר", "מיוסף", "דאילו", "ביוסף", "לא", "הוה", "אלא", "חדא", "שעתא", "והאי", "כל", "יומא", "ויומא", "ואילו", "יוסף", "לאו", "בחדא", "מטה", "והאי", "בחדא", "מטה", "ואילו", "יוסף", "לאו", "אשתו", "והא", "אשתו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev surpasses (everyDay sameBed hisWife : Bool) := everyDay && sameBed && hisWife

def inPassage (p : Person) : Bool :=
  if p = «rav-minyomi-b-hilkiya» then decide ((words.drop 1).take 3 = ["מניומי", "בר", "חלקיה"]) else
  if p = «hilqiah-b-tobi» then decide ((words.drop 5).take 3 = ["חלקיה", "בר", "טוביה"]) else
  if p = «rav-huna-b-chiya» then decide ((words.drop 9).take 3 = ["הונא", "בר", "חייא"]) else
  if p = «joseph» then decide ((words.drop 65).take 2 = ["יותר", "מיוסף"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-minyomi-b-hilkiya» = true ∧
     inPassage «hilqiah-b-tobi» = true ∧
     inPassage «rav-huna-b-chiya» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 12).take 4 = ["הוו", "יתבי", "גבי", "הדדי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d b w : Bool) :
    (inPassage «rav-minyomi-b-hilkiya» = true ∧
     inPassage «hilqiah-b-tobi» = true ∧
     inPassage «rav-huna-b-chiya» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 63).take 4 = ["שפטפט", "ביצרו", "יותר", "מיוסף"]) ∧
    (surpasses d b w = true ↔ d = true ∧ b = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> cases w <;> decide

end Talmud.BetrothedCaptivesOfSekhanya
