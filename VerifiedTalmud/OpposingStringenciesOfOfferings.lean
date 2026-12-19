import VerifiedTalmud.Catalog
/-! 17b:4–8. Read Rava’s reservations about Rabbi Shimon’s inferences. Blood and fats meet the coinage requirement, sanctity from birth meets additional rites, and most-holy status meets sanctity from birth. Encode each opposing feature as a rebuttal to strict priority. Being wholly consumed supports one comparison. The reply first points to atonement and then to the two modes of consumption. Within the proposed arguments either objection suffices independently. -/
namespace Talmud.OpposingStringenciesOfOfferings
open Catalog

def paragraph4 : List String := ["ומאי", "חומרא", "דתודה", "ושלמים", "ממעשר", "שכן", "טעונין", "מתן", "דמים", "ואימורין", "לגבי", "מזבח", "אדרבה", "מעשר", "חמור", "שכן", "טעונין", "כסף", "צורה"]
def paragraph5 : List String := ["ומאי", "חומרא", "דבכור", "מתודה", "ושלמים", "שכן", "קדושתו", "מרחם", "אדרבה", "תודה", "ושלמים", "חמורים", "שכן", "טעונים", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]
def paragraph6 : List String := ["ומאי", "חומרא", "דחטאת", "ואשם", "מבכור", "שכן", "קדשי", "קדשים", "אדרבה", "בכור", "חמור", "שכן", "קדושתו", "מרחם"]
def paragraph7 : List String := ["ומאי", "חומרא", "דעולה", "מחטאת", "ואשם", "שכן", "כליל", "אדרבה", "חטאת", "ואשם", "חמירי", "שכן", "מכפרי"]
def paragraph8 : List String := ["וכולהו", "חמירי", "מעולה", "דאית", "בהו", "שתי", "אכילות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def context17bp2 : List String := ["אמר", "רבא", "דילידא", "אימיה", "כר\"ש", "תיליד", "ואי", "לא", "לא", "תיליד", "ואע\"ג", "דאית", "להו", "פירכא"]
def context17bp9 : List String := ["אלא", "מאי", "דילידא", "אימיה", "כרבי", "שמעון", "דלמאי", "דסבירא", "ליה", "לדידיה", "מסרס", "ליה", "לקרא", "ודריש", "ליה"]
def stronger (hasReason rebutted : Bool) := hasReason && !rebutted
def grounds (atonement twoUses : Bool) := atonement || twoUses
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context17bp2.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((context17bp9.drop 4).take 2 = ["כרבי", "שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 5 = ["מתן", "דמים", "ואימורין", "לגבי", "מזבח"] ∧
     (words.drop 17).take 2 = ["כסף", "צורה"] ∧
     (words.drop 25).take 2 = ["קדושתו", "מרחם"] ∧
     (words.drop 33).take 5 = ["סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"] ∧
     (words.drop 43).take 3 = ["שכן", "קדשי", "קדשים"]) ∧
    (stronger true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 57).take 2 = ["שכן", "כליל"] ∧
     (words.drop 63).take 2 = ["שכן", "מכפרי"] ∧
     (words.drop 68).take 4 = ["דאית", "בהו", "שתי", "אכילות"]) ∧
    (stronger true (grounds a t) = true ↔ a = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.OpposingStringenciesOfOfferings
