import VerifiedTalmud.Catalog
/-! 34b:1–3. First flag: the offender is flogged; second: he is liable to death. Rabbi Meir holds that one may be flogged and also pay, but not be executed and also pay. First flag: the kid was stolen before; second: it was slaughtered during a break-in. If he already stole it he is liable to pay fourfold; if he stole and slaughtered it in the break-in he is exempt, since without the theft there is no slaughter. -/
namespace Talmud.StolenKidSlaughteredInABreakIn
open Catalog

def paragraph1 : List String := ["ור'", "מאיר", "לוקה", "ומשלם", "אית", "ליה", "מת", "ומשלם", "לית", "ליה", "ושאני", "הני", "דחידוש", "הוא", "שחידשה", "תורה", "בקנס", "אע\"ג", "דמיקטיל", "משלם", "ואזדא", "רבה", "לטעמיה", "דאמר", "רבה", "היה", "גדי", "גנוב", "לו", "וטבחו", "בשבת", "חייב", "שכבר", "נתחייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "שבת", "גנב", "וטבח", "בשבת", "פטור", "שאם", "אין", "גניבה", "אין", "טביחה", "ואין", "מכירה"]
def paragraph2 : List String := ["ואמר", "רבה", "היה", "גדי", "גנוב", "לו", "וטבחו", "במחתרת", "חייב", "שכבר", "נתחייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "מחתרת", "גנב", "וטבח", "במחתרת", "פטור", "שאם", "אין", "גניבה", "אין", "טביחה", "ואין", "מכירה"]
def paragraph3 : List String := ["וצריכא", "דאי", "אשמעינן", "שבת", "משום", "דאיסורה", "איסור", "עולם", "אבל", "מחתרת", "דאיסור", "שעה", "הוא", "אימא", "לא", "ואי", "אשמעינן", "מחתרת", "משום", "דמחתרתו", "זו", "היא", "התראתו", "אבל", "שבת", "דבעיא", "התראה", "אימא", "לא", "צריכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev paysAlso (flogged executed : Bool) : Bool := !executed
abbrev liableFourfold (stolenBefore inBreakIn : Bool) : Bool := stolenBefore || !inBreakIn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ור'", "מאיר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 23).take 2 = ["דאמר", "רבה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 8 = ["לוקה", "ומשלם", "אית", "ליה", "מת", "ומשלם", "לית", "ליה"]) ∧
    (paysAlso true false = true ∧ paysAlso f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 53).take 7 = ["היה", "גדי", "גנוב", "לו", "וטבחו", "במחתרת", "חייב"]) ∧
    (liableFourfold true b = true ∧ liableFourfold false true = false ∧ liableFourfold false false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.StolenKidSlaughteredInABreakIn
