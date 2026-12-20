import VerifiedTalmud.Catalog
/-! 31b:5, 31b:6, 31b:15. Hold any independent motive for recording a date fixed. With no right to produce in the case posed, that independent motive alone remains. The kinship concern can remain. In the answer to Rav Aḥa son of Rav Yosef, distinguish majority use of money here from majority use of deeds in the comparison. Use two forms and count only which is more common. Contrast the restriction with Rabbi Shimon’s permission in this case. The stated fear concerns reading the two actions as dividing one household. -/
namespace Talmud.WhyDateABetrothalDocument
open Catalog

def paragraph5 : List String := ["ומפני", "מה", "לא", "תקנו", "זמן", "בקידושין", "הניחא", "למ\"ד", "משום", "פירי", "ארוסה", "לית", "לה", "פירי"]
def paragraph6 : List String := ["אלא", "למ\"ד", "משום", "בת", "אחותו", "ליתקין", "זמן"]
def paragraph15 : List String := ["ונייבם", "לחדא", "וניחלוץ", "לחדא", "גזירה", "שמא", "יאמרו", "בית", "אחד", "מקצתו", "בנוי"]
def context31bp8 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "יוסף", "לרב", "אשי", "והא", "עבדא", "דאיכא", "דקני", "בכספא", "ואיכא", "בשטרא", "ותקון", "רבנן", "זמן", "התם", "רובא", "בשטרא", "הכא", "רובא", "בכספא"]
def context31bp7 : List String := ["משום", "דאיכא", "דמקדש", "בכספא", "ואיכא", "דמקדש", "בשטרא", "לא", "תקון", "רבנן", "זמן"]
def context31bp13 : List String := ["שנאמר", "(דברים", "כה,", "ה)", "ומת", "אחד", "מהן", "יבמה", "יבא", "עליה", "שעליה", "זיקת", "יבם", "אחד", "ולא", "שעליה", "זיקת", "ב'", "יבמין", "רבי", "שמעון", "אומר", "מייבם", "לאיזו", "שירצה", "וחולץ", "לשניה:"]
def context32ap1 : List String := ["ומקצתו", "חלוץ"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph15

def dateGround (produce kinship : Bool) := produce || kinship
def splitHouse (same married released : Bool) := same && married && released

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yosef» then decide ((context31bp8.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "יוסף"]) else
  if p = «rav-ashi» then decide ((context31bp8.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «shimon-bar-yochai» then decide ((context31bp13.drop 19).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem produce (other : Bool) :
    ((words.drop 10).take 4 = ["ארוסה", "לית", "לה", "פירי"]) ∧
    (dateGround false other = other ∧ (dateGround true other ≠ dateGround false other ↔ other = false)) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem usualForm (deeds money payment papers : Nat) :
    (inPassage «rav-aha-b-yosef» = true ∧
     inPassage «rav-ashi» = true ∧
     (context31bp7.drop 2).take 2 = ["דמקדש", "בכספא"] ∧
     (words.drop 16).take 5 = ["משום", "בת", "אחותו", "ליתקין", "זמן"]) ∧
    (deeds < money → payment < papers → 2*deeds < deeds + money ∧ payment + papers < 2*papers) := by
  refine ⟨by decide, ?_⟩
  omega

theorem newHouseQuestion (same m r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context32ap1.drop 0).take 2 = ["ומקצתו", "חלוץ"] ∧
     (words.drop 25).take 7 = ["גזירה", "שמא", "יאמרו", "בית", "אחד", "מקצתו", "בנוי"]) ∧
    (splitHouse same m r ≠ splitHouse false m r ↔ same = true ∧ m = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> cases m <;> cases r <;> decide

end Talmud.WhyDateABetrothalDocument
