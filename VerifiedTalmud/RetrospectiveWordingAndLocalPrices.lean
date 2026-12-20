import VerifiedTalmud.Catalog
/-! 31b:4, 31b:7, 31b:10. In Abaye’s midday case an actual selection has already occurred. Treat being no later than speech as necessary for the retrospective reading. Actual knowledge is not implied. For the argument following Rav Ḥisda, assume equal quantities and the local valuation stated in the answer. Reversing the strict price order reverses the classification as a cheaper substitute. For a vow left binding compare the elapsed time since the vow with counting only from the ruling. When it is released the mishna instead describes the separated animal returning to the herd. -/
namespace Talmud.RetrospectiveWordingAndLocalPrices
open Catalog

def paragraph4 : List String := ["ומי", "מצית", "אמרת", "דקאים", "בטיהרא", "עסיק", "והקתני", "דינר", "של", "זהב", "שיעלה", "תני", "שעלה", "חבית", "של", "יין", "שתעלה", "תני", "שעלתה"]
def paragraph7 : List String := ["ואלא", "מאי", "בעין", "רעה", "מקדיש", "חבית", "של", "יין", "שתעלה", "בידי", "ראשון", "ועלה", "של", "שמן", "בש\"א", "הקדש", "והא", "שמן", "עדיף", "מיין", "אי", "משום", "הא", "לא", "קשיא", "בגלילא", "שנו", "דחמרא", "עדיף", "ממשחא"]
def paragraph10 : List String := ["מתני׳", "מי", "שנדר", "בנזיר", "ונשאל", "לחכם", "ואסרו", "מונה", "משעה", "שנדר", "נשאל", "לחכם", "והתירו", "היתה", "לו", "בהמה", "מופרשת", "תצא", "ותרעה", "בעדר"]
def context31bp3 : List String := ["אביי", "אמר", "לא", "קס\"ד", "דקאים", "בצפרא", "אלא", "הכא", "במאי", "עסקינן", "דקאים", "בטיהרא", "ואמר", "שור", "שחור", "שיצא", "מביתי", "ראשון", "ליהוי", "הקדש", "ואמרו", "ליה", "לבן", "נפק", "ואמר", "להון", "אי", "הוה", "ידענא", "דלבן", "נפק", "לא", "אמרי", "שחור"]
def context31bp5 : List String := ["אמר", "רב", "חסדא", "אוכמא", "בחיורא", "לקיא", "חיורא", "באוכמא", "לקיא", "תנן", "שחור", "שיצא", "מביתי", "ראשון", "הקדש", "קס\"ד", "כי", "מקדיש", "בעין", "רעה", "מקדיש", "ואמרי", "ב\"ש", "הוי", "הקדש"]
def context31bp6 : List String := ["ואלא", "מאי", "בעין", "יפה", "מקדיש", "דינר", "של", "זהב", "שיעלה", "בידי", "ראשון", "ועלה", "כסף", "בש\"א", "הקדש"]
def words : List String := paragraph4 ++ paragraph7 ++ paragraph10

def knownAt (event speech : Nat) := event ≤ speech
def lessValuable (expected actual : Nat) := actual < expected

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context31bp3.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «rav-chisda» then decide ((context31bp5.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem pastTense (event speech : Nat) :
    (inPassage «abaye» = true ∧
     (context31bp3.drop 26).take 8 = ["אי", "הוה", "ידענא", "דלבן", "נפק", "לא", "אמרי", "שחור"] ∧
     (words.drop 7).take 6 = ["דינר", "של", "זהב", "שיעלה", "תני", "שעלה"] ∧
     (words.drop 17).take 2 = ["תני", "שעלתה"]) ∧
    (event < speech → knownAt event speech ∧ ¬knownAt speech event) := by
  refine ⟨by decide, ?_⟩
  unfold knownAt
  omega

theorem galilee (oil wine silver gold : Nat) :
    (inPassage «rav-chisda» = true ∧
     (context31bp6.drop 5).take 8 = ["דינר", "של", "זהב", "שיעלה", "בידי", "ראשון", "ועלה", "כסף"] ∧
     (words.drop 35).take 4 = ["והא", "שמן", "עדיף", "מיין"] ∧
     (words.drop 44).take 5 = ["בגלילא", "שנו", "דחמרא", "עדיף", "ממשחא"]) ∧
    (oil < wine → silver < gold → lessValuable wine oil ∧ lessValuable gold silver ∧ ¬lessValuable oil wine) := by
  refine ⟨by decide, ?_⟩
  unfold lessValuable
  omega

theorem fromVow (start decision now : Nat) :
    ((words.drop 55).take 4 = ["ואסרו", "מונה", "משעה", "שנדר"] ∧
     (words.drop 61).take 8 = ["והתירו", "היתה", "לו", "בהמה", "מופרשת", "תצא", "ותרעה", "בעדר"]) ∧
    (start ≤ decision → decision ≤ now → (now-start) - (now-decision) = decision-start) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RetrospectiveWordingAndLocalPrices
