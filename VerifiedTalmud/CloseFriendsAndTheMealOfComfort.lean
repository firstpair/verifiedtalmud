import VerifiedTalmud.Catalog
/-! 26b:21, 26b:23, 26b:25. Model the stated occasions as separate grounds, evoking grief in the case of a minor and honoring one’s wife at the death of her parent. The shared gesture does not identify the reason. Use the explicit two branches in the baraita. Compare the full mishna on 24b, which has “only,” with its shorter citation here. In the following episode Rava and Abba bar Marta, also called Abba bar Minyomi, act on different estimates of closeness. Use the continuation concerning a mourner traveling with others. Model a positive target reduction limited by what is practicable. Zero reduction then means there was no capacity, the case of continuing with the partners. -/
namespace Talmud.CloseFriendsAndTheMealOfComfort
open Catalog

def paragraph21 : List String := ["ומקרעין", "לקטן", "מפני", "עגמת", "נפש", "וקורעין", "על", "חמיו", "ועל", "חמותו", "מפני", "כבוד", "אשתו"]
def paragraph23 : List String := ["ואין", "מברין", "על", "מטות", "זקופות:", "ת\"ר", "ההולך", "לבית", "האבל", "אם", "היה", "לבו", "גס", "בו", "יברוהו", "על", "מטות", "כפויות", "ואם", "לאו", "יברוהו", "על", "מטות", "זקופות"]
def paragraph25 : List String := ["תנו", "רבנן", "ההולך", "ממקום", "למקום"]
def context26bp24 : List String := ["רבא", "איתרע", "ביה", "מילתא", "על", "לגביה", "אבא", "בר", "מרתא", "דהוא", "אבא", "בר", "מניומי", "רבא", "זקיף", "אבא", "בר", "מרתא", "כפי", "אמר", "כמה", "לית", "ביה", "דעתא", "להאי", "צורבא", "מרבנן"]
def context24bp12 : List String := ["מתני׳", "אין", "קורעין", "ולא", "חולצין", "ואין", "מברין", "אלא", "קרוביו", "של", "מת", "ואין", "מברין", "אלא", "על", "מטה", "זקופה:"]
def context27ap1 : List String := ["אם", "יכול", "למעט", "בעסקו", "ימעט", "ואם", "לאו", "יגלגל", "עמהן"]
def words : List String := paragraph21 ++ paragraph23 ++ paragraph25

def motivations (child inLaw : Bool) := (child,inLaw)
def upright (close : Bool) := !close
def reduceBy (possible requested : Nat) := min possible requested

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context26bp24.drop 0).take 4 = ["רבא", "איתרע", "ביה", "מילתא"]) else
  if p = «abba-b-marta» then decide ((context26bp24.drop 6).take 7 = ["אבא", "בר", "מרתא", "דהוא", "אבא", "בר", "מניומי"]) else
  false

theorem motives (c i : Bool) :
    ((words.drop 0).take 5 = ["ומקרעין", "לקטן", "מפני", "עגמת", "נפש"] ∧
     (words.drop 10).take 3 = ["מפני", "כבוד", "אשתו"]) ∧
    ((motivations c i).1 ≠ (motivations c i).2 ↔ (c || i) = true ∧ (c && i) = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem familiarity (host visitor : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abba-b-marta» = true ∧
     (context24bp12.drop 11).take 6 = ["ואין", "מברין", "אלא", "על", "מטה", "זקופה:"] ∧
     (words.drop 22).take 15 = ["אם", "היה", "לבו", "גס", "בו", "יברוהו", "על", "מטות", "כפויות", "ואם", "לאו", "יברוהו", "על", "מטות", "זקופות"]) ∧
    (upright host ≠ upright visitor ↔ host ≠ visitor) := by
  refine ⟨by decide, ?_⟩
  cases host <;> cases visitor <;> decide

theorem travel (n target : Nat) :
    ((context27ap1.drop 0).take 9 = ["אם", "יכול", "למעט", "בעסקו", "ימעט", "ואם", "לאו", "יגלגל", "עמהן"] ∧
     (words.drop 37).take 5 = ["תנו", "רבנן", "ההולך", "ממקום", "למקום"]) ∧
    (0 < target → (reduceBy n target = 0 ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold reduceBy
  omega

end Talmud.CloseFriendsAndTheMealOfComfort
