import VerifiedTalmud.Catalog
/-! 38b:6–8. The second flag says the two can tell the occupant. Rav holds that word passes from friend to friend. The first flag says the protest names the land he holds by robbery. -/
namespace Talmud.ProtestThatCanReachHim
open Catalog

def paragraph6 : List String := ["דאמר", "רב", "ענן", "לדידי", "מפרשא", "לי", "מיניה", "דמר", "שמואל", "מיחה", "בפני", "שני", "בני", "אדם", "שיכולים", "לומר", "לו", "הויא", "מחאה", "מיחה", "בפני", "שני", "בני", "אדם", "שאין", "יכולין", "לומר", "לו", "לא", "הויא", "מחאה", "ורב", "חברך", "חברא", "אית", "ליה", "וחברא", "דחברך", "חברא", "אית", "ליה"]
def paragraph7 : List String := ["אמר", "רבא", "הלכתא", "אין", "מחזיקין", "בנכסי", "בורח", "ומחאה", "שלא", "בפניו", "הויא", "מחאה", "תרתי", "לא", "קשיא", "כאן", "בורח", "מחמת", "ממון", "כאן", "בורח", "מחמת", "מרדין:"]
def paragraph8 : List String := ["היכי", "דמי", "מחאה", "אמר", "רב", "זביד", "פלניא", "גזלנא", "הוא", "לא", "הויא", "מחאה", "פלניא", "גזלנא", "הוא", "דנקיט", "לה", "לארעאי", "בגזלנותא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev countsAsProtest (namesTheLand canReachHim : Bool) := namesTheLand && canReachHim

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 0).take 3 = ["דאמר", "רב", "ענן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["דמר", "שמואל"]) else
  if p = «rava» then decide ((words.drop 41).take 3 = ["אמר", "רבא", "הלכתא"]) else
  if p = «rav-zevid» then decide ((words.drop 67).take 3 = ["אמר", "רב", "זביד"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 19).take 12 = ["מיחה", "בפני", "שני", "בני", "אדם", "שאין", "יכולין", "לומר", "לו", "לא", "הויא", "מחאה"]) ∧
    (countsAsProtest true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 70).take 6 = ["פלניא", "גזלנא", "הוא", "לא", "הויא", "מחאה"]) ∧
    (countsAsProtest false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ProtestThatCanReachHim
