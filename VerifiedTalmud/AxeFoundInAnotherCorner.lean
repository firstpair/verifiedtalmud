import VerifiedTalmud.Catalog
/-! 10b:1–3. The flags mark that the axe was moved or lost and that the Rabbis’ view is applied. They presume an impure person entered and took it. Same flags. He presumes the owner lent or moved it and forgot, so the house stays pure. Rabban Shimon ben Gamliel of this baraita is taken as the Tanna of Usha, rabban-shimon-b-gamliel-(ii). -/
namespace Talmud.AxeFoundInAnotherCorner
open Catalog

def paragraph1 : List String := ["הניח", "בזוית", "זו", "ומצא", "בזוית", "אחרת", "פלוגתא", "דרשב\"ג", "ורבנן", "דתניא", "קרדום", "שאבד", "בבית", "הבית", "טמא", "שאני", "אומר", "אדם", "טמא", "נכנס", "לשם", "ונטלו", "רשב\"ג", "אומר", "הבית", "טהור", "שאני", "אומר", "השאילו", "לאחר", "ושכח", "או", "שנטלו", "מזוית", "זו", "והניח", "בזוית", "האחרת", "ושכח"]
def paragraph2 : List String := ["זוית", "מאן", "דכר", "שמיה"]
def paragraph3 : List String := ["חסורי", "מחסרא", "והכי", "קתני", "קרדום", "שאבד", "בבית", "הבית", "טמא", "שאני", "אומר", "אדם", "טמא", "נכנס", "לשם", "ונטלו", "או", "שהניחו", "בזוית", "זו", "ומצאו", "בזוית", "אחרת", "הבית", "טמא", "שאני", "אומר", "אדם", "טמא", "נכנס", "לשם", "ונטלו", "מזוית", "זו", "והניחו", "בזוית", "אחרת", "רשב\"ג", "אומר", "הבית", "טהור", "שאני", "אומר", "השאילו", "לאחר", "ושכח", "או", "שנטלו", "מזוית", "זו", "והניח", "בזוית", "זו", "ושכח"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev houseImpure (moved followsRabbis : Bool) : Bool := moved && followsRabbis

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 22).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 13).take 9 = ["הבית", "טמא", "שאני", "אומר", "אדם", "טמא", "נכנס", "לשם", "ונטלו"]) ∧
    (houseImpure m r = true → r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 23).take 8 = ["אומר", "הבית", "טהור", "שאני", "אומר", "השאילו", "לאחר", "ושכח"]) ∧
    (houseImpure m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AxeFoundInAnotherCorner
