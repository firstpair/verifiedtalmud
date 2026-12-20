import VerifiedTalmud.Catalog
/-! 166b:1, 166b:2–3, 166b:4–5. After Rabban Shimon ben Gamliel’s intervention a pair cost a quarter silver dinar. In quarter-dinar units four pairs then cost one dinar. Compare any earlier price of at least a full silver dinar per pair. Compare the unpointed spellings. Appending yod changes a final nun to a medial nun, so a literal prefix test on the written characters would miss both examples. Both one of two and two of four are half. If at least one letter survives, two missing letters can erase a majority of a three-letter name while one cannot erase a majority. -/
namespace Talmud.BirdPricesAndIncompleteNames
open Catalog

def paragraph1 : List String := ["ועמדו", "קינין", "בו", "ביום", "ברבעתים:"]
def paragraph2 : List String := ["כתוב", "מלמעלה", "וכו':", "תנו", "רבנן", "ילמד", "התחתון", "מן", "העליון", "באות", "אחת", "אבל", "לא", "בשתי", "אותיות"]
def paragraph3 : List String := ["כגון", "חנן", "מחנני", "וענן", "מענני"]
def paragraph4 : List String := ["מאי", "שנא", "שתי", "אותיות", "דלא", "דלמא", "מיתרמי", "שם", "בן", "ארבע", "אותיות", "והוה", "ליה", "פלגיה", "דשמא", "אי", "הכי", "אות", "אחת", "נמי", "דלמא", "מיתרמי", "שם", "בן", "שתי", "אותיות", "והוה", "ליה", "פלגיה", "דשמא"]
def paragraph5 : List String := ["אלא", "שתי", "אותיות", "היינו", "טעמא", "דלמא", "מיתרמי", "שם", "בן", "שלש", "אותיות", "והוה", "ליה", "רובא", "דשמא"]
def context166ap7 : List String := ["מעשה", "ועמדו", "קינים", "בירושלים", "בדינרי", "זהב", "אמר", "רבן", "שמעון", "בן", "גמליאל", "המעון", "הזה", "אם", "אלין", "הלילה", "עד", "שיהו", "בדינרין", "נכנס", "לבית", "דין", "ולימד", "האשה", "שהיו", "עליה", "חמש", "לידות", "ודאות", "חמש", "זיבות", "ודאות", "מביאה", "קרבן", "אחד", "ואוכלת", "בזבחים", "ואין", "השאר", "עליה", "חובה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5

def majorityLost (total missing : Nat) := total < 2*missing

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel» then decide ((context166ap7.drop 6).take 5 = ["אמר", "רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem price (earlier : Nat) :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 0).take 5 = ["ועמדו", "קינין", "בו", "ביום", "ברבעתים:"]) ∧
    (4 ≤ earlier → (4:Nat)*1 = 4 ∧ 4*1 ≤ earlier ∧ 4*1 < 4*earlier) := by
  refine ⟨by decide, ?_⟩
  omega

theorem suffix :
    ((words.drop 10).take 10 = ["ילמד", "התחתון", "מן", "העליון", "באות", "אחת", "אבל", "לא", "בשתי", "אותיות"] ∧
     (words.drop 20).take 5 = ["כגון", "חנן", "מחנני", "וענן", "מענני"]) ∧
    ("חנני".length = "חנן".length + 1 ∧ "ענני".length = "ענן".length + 1 ∧ "חנן" ++ "י" ≠ "חנני" ∧ "ענן" ++ "י" ≠ "ענני") := by
  refine ⟨by decide, ?_⟩
  decide

theorem strictMajority (n : Nat) :
    ((words.drop 32).take 8 = ["שם", "בן", "ארבע", "אותיות", "והוה", "ליה", "פלגיה", "דשמא"] ∧
     (words.drop 62).take 8 = ["שם", "בן", "שלש", "אותיות", "והוה", "ליה", "רובא", "דשמא"]) ∧
    (2 ≤ n → ¬ majorityLost n 1 ∧ ¬ majorityLost 4 2 ∧ majorityLost 3 2) := by
  refine ⟨by decide, ?_⟩
  unfold majorityLost
  omega

end Talmud.BirdPricesAndIncompleteNames
