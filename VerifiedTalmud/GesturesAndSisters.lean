import VerifiedTalmud.Catalog
/-! 112b:5–6, 112b:11–12, 112b:13–14, 112b:15–16, 112b:22. Confine the model to the deafness cases and assume gestures remain possible. A husband who loses capacity after a full marriage cannot substitute gestures as he could in the first case. Record divorce of the existing wife, ḥalitza and lasting prohibition. Given a weaker marriage to her sister, the surviving brother’s ability to perform ḥalitza separates the outcomes. When the competent pair survive, the sister exemption applies. In the other direction the weaker marriage must end and the widow remains prohibited. Return availability of ḥalitza and ability to divorce after levirate marriage. Compare a full bond with a deaf surviving brother to a weaker bond with a deaf widow. Represent the concern across the page that an indefinitely available refusal deters prospective husbands. The minor’s right has a time limit. -/
namespace Talmud.GesturesAndSisters
open Catalog

def paragraph5 : List String := ["מתני׳", "חרש", "שנשא", "פקחת", "ופקח", "שנשא", "חרשת", "אם", "רצה", "להוציא", "יוציא", "ואם", "רצה", "לקיים", "יקיים", "כשם", "שהוא", "כונס", "ברמיזה", "כך", "הוא", "מוציא", "ברמיזה"]
def paragraph6 : List String := ["פקח", "שנשא", "פקחת", "ונתחרשה", "אם", "רצה", "יוציא", "ואם", "רצה", "יקיים", "נשתטית", "לא", "יוציא", "נתחרש", "הוא", "או", "נשתטה", "אינו", "מוציאה", "עולמית"]
def paragraph11 : List String := ["מת", "פקח", "בעל", "הפקחת", "מה", "יעשה", "חרש", "בעל", "פקחת", "מוציא", "אשתו", "בגט", "ואשת", "אחיו", "אסורה", "לעולם"]
def paragraph12 : List String := ["שני", "אחין", "פקחין", "נשואין", "לשתי", "אחיות", "אחת", "חרשת", "ואחת", "פקחת", "מת", "פקח", "בעל", "חרשת", "מה", "יעשה", "פקח", "בעל", "פקחת", "תצא", "משום", "אחות", "אשה", "מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "פקח", "בעל", "החרשת", "מוציא", "את", "אשתו", "בגט", "ואת", "אשת", "אחיו", "בחליצה"]
def paragraph13 : List String := ["שני", "אחין", "אחד", "חרש", "ואחד", "פקח", "נשואין", "לשתי", "אחיות", "אחת", "חרשת", "ואחת", "פקחת", "מת", "חרש", "בעל", "חרשת", "מה", "יעשה", "פקח", "בעל", "פקחת", "תצא", "משום", "אחות", "אשה"]
def paragraph14 : List String := ["מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "חרש", "בעל", "חרשת", "מוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "אסורה", "לעולם"]
def paragraph15 : List String := ["שני", "אחין", "אחד", "חרש", "ואחד", "פקח", "נשואין", "לשתי", "נכריות", "פקחות", "מת", "חרש", "בעל", "פקחת", "מה", "יעשה", "פקח", "בעל", "פקחת", "או", "חולץ", "או", "מייבם", "מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "חרש", "בעל", "פקחת", "כונס", "ואינו", "מוציא", "לעולם"]
def paragraph16 : List String := ["שני", "אחין", "פקחין", "נשואין", "לב'", "נכריות", "אחת", "פקחת", "ואחת", "חרשת", "מת", "פקח", "בעל", "חרשת", "מה", "יעשה", "פקח", "בעל", "פקחת", "כונס", "ואם", "רצה", "להוציא", "יוציא", "מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "פקח", "בעל", "חרשת", "או", "חולץ", "או", "מייבם"]
def paragraph22 : List String := ["ומ\"ש", "קטנה", "דממאנה", "ומ\"ש", "חרשת", "דלא", "ממאנה", "דא\"כ"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph22
def context112bp7 : List String := ["אמר", "רבי", "יוחנן", "בן", "נורי", "מפני", "מה", "האשה", "שנתחרשה", "יוצאה", "והאיש", "שנתחרש", "אינו", "מוציא", "אמרו", "לו", "אינו", "דומה", "האיש", "המגרש", "לאשה", "המתגרשת", "שהאשה", "יוצאה", "לרצונה", "ושלא", "לרצונה", "והאיש", "אינו", "מוציא", "אלא", "לרצונו"]
def context112bp10 : List String := ["שני", "אחין", "אחד", "חרש", "ואחד", "פקח", "נשואין", "לשתי", "אחיות", "פקחות", "מת", "חרש", "בעל", "הפקחת", "מה", "יעשה", "פקח", "בעל", "הפקחת", "תצא", "משום", "אחות", "אשה"]
def context113ap1 : List String := ["מימנעי", "ולא", "נסבי", "לה"]
def canEnd (gestureMarriage husbandCapable : Bool) := gestureMarriage || husbandCapable
def sisters (wifeFull canRelease : Bool) := (!wifeFull, !wifeFull && canRelease, !wifeFull && !canRelease)
def unrelated (survivorCapable widowCapable weakerBond : Bool) :=
  (survivorCapable && widowCapable, survivorCapable || weakerBond)
def stable (unlimitedRefusal : Bool) := !unlimitedRefusal
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((context112bp7.drop 0).take 5 = ["אמר", "רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem consent  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 15).take 8 = ["כשם", "שהוא", "כונס", "ברמיזה", "כך", "הוא", "מוציא", "ברמיזה"] ∧
     (words.drop 36).take 4 = ["נתחרש", "הוא", "או", "נשתטה"]) ∧
    (canEnd true false = true ∧ canEnd false false = false ∧ canEnd false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whichRelease  :
    ((words.drop 55).take 4 = ["ואשת", "אחיו", "אסורה", "לעולם"] ∧
     (words.drop 95).take 4 = ["ואת", "אשת", "אחיו", "בחליצה"]) ∧
    (((context112bp10.drop 0).take 10 = ["שני", "אחין", "אחד", "חרש", "ואחד", "פקח", "נשואין", "לשתי", "אחיות", "פקחות"]) ∧ (sisters false false = (true,false,true) ∧ sisters false true = (true,true,false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem asymmetricPair  :
    ((words.drop 112).take 4 = ["מת", "חרש", "בעל", "חרשת"] ∧
     (words.drop 129).take 5 = ["מה", "יעשה", "חרש", "בעל", "חרשת"]) ∧
    (sisters true true = (false,false,false) ∧ sisters false false = (true,false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem unrelatedWomen  :
    ((words.drop 174).take 4 = ["כונס", "ואינו", "מוציא", "לעולם"] ∧
     (words.drop 197).take 5 = ["כונס", "ואם", "רצה", "להוציא", "יוציא"]) ∧
    (unrelated false true false = (false,false) ∧ unrelated true false true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem refusal  :
    ((words.drop 218).take 4 = ["ומ\"ש", "חרשת", "דלא", "ממאנה"]) ∧
    (((context113ap1.drop 0).take 4 = ["מימנעי", "ולא", "נסבי", "לה"]) ∧ (stable true = false ∧ stable false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GesturesAndSisters
