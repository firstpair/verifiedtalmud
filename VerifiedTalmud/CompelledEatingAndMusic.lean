import VerifiedTalmud.Catalog
/-! 28a:18. For the ruling sent to Shmuel’s father, Rav Ashi explains external compulsion. With actual consumption fixed and no specific ritual purpose, removing the purpose requirement still leaves competence necessary. Rava applies the inference to a person playing music. Compare an extra intent rule suggested by the memorial language with his conclusion, holding the competent actor fixed and testing whether the sound itself qualifies. -/
namespace Talmud.CompelledEatingAndMusic
open Catalog

def words : List String := ["פשיטא", "היינו", "הך", "מהו", "דתימא", "התם", "אכול", "מצה", "אמר", "רחמנא", "והא", "אכל"]
def context28ap16 : List String := ["שלחו", "ליה", "לאבוה", "דשמואל", "כפאו", "ואכל", "מצה", "יצא", "כפאו", "מאן", "אילימא", "כפאו", "שד", "והתניא", "עתים", "חלים", "עתים", "שוטה", "כשהוא", "חלים", "הרי", "הוא", "כפקח", "לכל", "דבריו", "כשהוא", "שוטה", "הרי", "הוא", "כשוטה", "לכל", "דבריו"]
def context28ap17 : List String := ["אמר", "רב", "אשי", "שכפאוהו", "פרסיים", "אמר", "רבא", "זאת", "אומרת", "התוקע", "לשיר", "יצא"]
def context28bp1 : List String := ["אבל", "הכא", "(ויקרא", "כג,", "כד)", "זכרון", "תרועה", "כתיב", "והאי", "מתעסק", "בעלמא", "הוא", "קמ\"ל", "אלמא", "קסבר", "רבא", "מצות", "אין", "צריכות", "כוונה"]


def fulfills (competent action directed requirePurpose : Bool) :=
  competent && action && (!requirePurpose || directed)

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((context28ap16.drop 2).take 2 = ["לאבוה", "דשמואל"]) else
  if p = «rav-ashi» then decide ((context28ap17.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rava» then decide ((context28ap17.drop 5).take 2 = ["אמר", "רבא"]) else
  false

theorem capacity (c : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rav-ashi» = true ∧
     (context28ap17.drop 3).take 2 = ["שכפאוהו", "פרסיים"] ∧
     (words.drop 5).take 7 = ["התם", "אכול", "מצה", "אמר", "רחמנא", "והא", "אכל"]) ∧
    (fulfills c true false false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem music (a i : Bool) :
    (inPassage «rava» = true ∧
     (context28bp1.drop 5).take 3 = ["זכרון", "תרועה", "כתיב"] ∧
     (context28bp1.drop 16).take 4 = ["מצות", "אין", "צריכות", "כוונה"] ∧
     (words.drop 0).take 3 = ["פשיטא", "היינו", "הך"]) ∧
    (fulfills true a i true ≠ fulfills true a i false ↔ a = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

end Talmud.CompelledEatingAndMusic
