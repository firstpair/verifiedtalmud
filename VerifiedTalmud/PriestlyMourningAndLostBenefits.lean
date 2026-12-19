import VerifiedTalmud.Catalog
/-! 90b:12–17. Fix priesthood. Even if wife status is conceded for a claimant, exclusion of an ineligible union defeats permission for either claimant in the case discussed. Compare the relevant women separately. Withdraw the interests in marital harmony and maintenance and the eligibility to marry a priest. Only the Levite woman’s tithe still requires the penalty identified by Rav Sheshet. -/
namespace Talmud.PriestlyMourningAndLostBenefits
open Catalog

def paragraph12 : List String := ["ולא", "זה", "וזה", "מטמאין", "לה:", "מנלן", "דכתיב", "(ויקרא", "כא,", "ב)", "כי", "אם", "לשארו", "הקרוב", "אליו", "ואמר", "מר", "שארו", "זו", "אשתו"]
def paragraph13 : List String := ["וכתיב", "(ויקרא", "כא,", "ד)", "לא", "יטמא", "בעל", "בעמיו", "להחלו", "יש", "בעל", "שמיטמא", "ויש", "בעל", "שאין", "מיטמא", "הא", "כיצד", "מיטמא", "הוא", "לאשתו", "כשרה", "ואינו", "מיטמא", "לאשתו", "פסולה:"]
def paragraph14 : List String := ["ולא", "זה", "וזה", "זכאין", "במציאתה", "וכו':", "טעמא", "מאי", "אמור", "רבנן", "מציאת", "אשה", "לבעלה", "כי", "היכי", "דלא", "תיהוי", "ליה", "איבה", "הכא", "תיהוי", "ליה", "איבה", "ואיבה:"]
def paragraph15 : List String := ["ובמעשה", "ידיה:", "טעמא", "מאי", "אמרי", "רבנן", "מעשה", "ידיה", "לבעלה", "משום", "דקאכלה", "מזוני", "הכא", "כיון", "דמזוני", "לית", "לה", "מעשה", "ידיה", "לאו", "דידיה:"]
def paragraph16 : List String := ["ולא", "מיפר", "נדריה:", "טעמא", "מאי", "אמר", "רחמנא", "בעל", "מיפר", "כדי", "שלא", "תתגנה", "הכא", "תתגנה", "ותתגנה:"]
def paragraph17 : List String := ["היתה", "בת", "ישראל", "נפסלה", "מן", "הכהונה", "וכו':"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context91ap2 : List String := ["ובת", "לוי", "מן", "המעשר", "מי", "מיפסלא", "בזנות", "והתני'", "לויה", "שנשבית", "או", "שנבעלה", "בעילת", "זנות", "נותנין", "לה", "מעשר", "ואוכלת", "אמר", "רב", "ששת", "קנסא:"]
def context91ap1 : List String := ["פשיטא", "בת", "לוי", "מן", "המעשר", "איצטריכא", "ליה"]
def mayDefile (wife eligible : Bool) := wife && eligible
inductive Benefit where
  | finding | earnings | vows | priesthood | tithe
  deriving DecidableEq
def available (b : Benefit) (harmony maintenance eligible penalized : Bool) := match b with
  | .finding | .vows => harmony
  | .earnings => maintenance
  | .priesthood => eligible
  | .tithe => !penalized
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context91ap2.drop 18).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase (first second : Bool) :
    ((words.drop 0).take 5 = ["ולא", "זה", "וזה", "מטמאין", "לה:"] ∧
     (words.drop 17).take 3 = ["שארו", "זו", "אשתו"] ∧
     (words.drop 38).take 8 = ["מיטמא", "הוא", "לאשתו", "כשרה", "ואינו", "מיטמא", "לאשתו", "פסולה:"]) ∧
    (mayDefile first false = false ∧ mayDefile second false = false ∧ (mayDefile first true = true ↔ first = true)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> decide

theorem consequence (b : Benefit) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 65).take 5 = ["הכא", "תיהוי", "ליה", "איבה", "ואיבה:"] ∧
     (words.drop 83).take 8 = ["כיון", "דמזוני", "לית", "לה", "מעשה", "ידיה", "לאו", "דידיה:"] ∧
     (words.drop 103).take 3 = ["הכא", "תתגנה", "ותתגנה:"] ∧
     (words.drop 106).take 7 = ["היתה", "בת", "ישראל", "נפסלה", "מן", "הכהונה", "וכו':"]) ∧
    (((context91ap1.drop 1).take 6 = ["בת", "לוי", "מן", "המעשר", "איצטריכא", "ליה"] ∧ (context91ap2.drop 18).take 4 = ["אמר", "רב", "ששת", "קנסא:"]) ∧ (available b false false false true = false ∧ (available b false false false false = true ↔ b = .tithe))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PriestlyMourningAndLostBenefits
