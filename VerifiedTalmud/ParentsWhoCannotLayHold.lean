import VerifiedTalmud.Catalog
/-! 45b:14–16. The flags mark a parent without a hand, mute, lame, blind and deaf. If any one applies the boy is not a stubborn and rebellious son; with none of them he can be. The first flag marks a verse that is wholly superfluous, the second the case of the rebellious son. There the whole verse is superfluous, so it is read exactly; that does not extend to other verses. -/
namespace Talmud.ParentsWhoCannotLayHold
open Catalog

def paragraph14 : List String := ["א\"ל", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "ומי", "לא", "בעינן", "קרא", "כדכתיב", "והתנן", "היה", "אחד", "מהן", "גידם", "או", "אילם", "או", "חיגר", "או", "סומא", "או", "חרש", "אינו", "נעשה", "בן", "סורר", "ומורה"]
def paragraph15 : List String := ["שנאמר", "(דברים", "כא,", "יט)", "ותפשו", "בו", "ולא", "גידמין", "(דברים", "כא,", "יט)", "והוציאו", "אותו", "ולא", "חיגרין", "(דברים", "כא,", "ז)", "ואמרו", "ולא", "אילמין", "(דברים", "כא,", "כ)", "בננו", "זה", "ולא", "סומין", "(דברים", "כא,", "כ)", "איננו", "שומע", "בקולנו", "ולא", "חרשין"]
def paragraph16 : List String := ["מאי", "טעמא", "לאו", "משום", "דבעינן", "קרא", "כדכתיב", "לא", "שאני", "התם", "דכוליה", "קרא", "יתירא", "הוא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev rebelliousSon (handless mute lame blind deaf : Bool) : Bool := !(handless || mute || lame || blind || deaf)
abbrev exactReading (superfluous rebelliousCase : Bool) : Bool := superfluous && rebelliousCase

def inPassage (p : Person) : Bool :=
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 1).take 5 = ["מר", "קשישא", "בריה", "דרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (m l b d : Bool) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 12 = ["היה", "אחד", "מהן", "גידם", "או", "אילם", "או", "חיגר", "או", "סומא", "או", "חרש"]) ∧
    (rebelliousSon true m l b d = false ∧ rebelliousSon false false false false false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> cases b <;> cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 74).take 7 = ["לא", "שאני", "התם", "דכוליה", "קרא", "יתירא", "הוא"]) ∧
    (exactReading s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ParentsWhoCannotLayHold
