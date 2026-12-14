import VerifiedTalmud.Catalog
/-! 16b:5–8. The first flag says the view is Rava’s, the second that the gentile owner took on loss from accident and depreciation. For Abaye the flock is the gentile’s, and so exempt from the firstborn obligation, only when he bears the loss. Both mishnayot speak of an owner who did not bear the loss; the flock is exempt because the gentile can seize the animal or its offspring, so a gentile hand is in the middle either way. -/
namespace Talmud.GentilesInvestmentFlockAndTheFirstborn
open Catalog

def paragraph5 : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "דקביל", "עליה", "אונסא", "וזולא", "והא", "דלא", "קביל", "עליה", "אונסא", "וזולא"]
def paragraph6 : List String := ["אמר", "ליה", "רבא", "דקביל", "עליה", "אונסא", "וזולא", "צאן", "ברזל", "קרית", "ליה", "ועוד", "מאי", "פסקא"]
def paragraph7 : List String := ["ועוד", "אדתני", "סיפא", "אבל", "מקבלין", "צאן", "ברזל", "מן", "העובד", "כוכבים", "ליפלוג", "וליתני", "בדידה", "בד\"א", "דלא", "קביל", "עליה", "אונסא", "וזולא", "אבל", "קביל", "עליה", "אונסא", "וזולא", "שפיר", "דמי"]
def paragraph8 : List String := ["אלא", "אמר", "רבא", "אידי", "ואידי", "דלא", "קביל", "עליה", "אונסא", "וזולא", "והכא", "גבי", "בכורה", "היינו", "טעמא", "דאילו", "אתי", "עובד", "כוכבים", "בעי", "זוזי", "ולא", "יהיב", "ליה", "תפיס", "לה", "לבהמה", "ואי", "לא", "משכח", "לה", "לבהמה", "תפיס", "ולדות", "דידה", "והרי", "יד", "עובד", "כוכבים", "באמצע", "וכל", "יד", "עובד", "כוכבים", "באמצע", "פטורה", "מן", "הבכורה:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev exemptFromFirstborn (ravaView gentileBearsLoss : Bool) : Bool := ravaView || gentileBearsLoss

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אמר", "אביי", "לא", "קשיא"]) else
  if p = «rava» then decide ((words.drop 55).take 4 = ["אלא", "אמר", "רבא", "אידי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 11 = ["הא", "דקביל", "עליה", "אונסא", "וזולא", "והא", "דלא", "קביל", "עליה", "אונסא", "וזולא"]) ∧
    (exemptFromFirstborn false true = true ∧ exemptFromFirstborn false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 58).take 7 = ["אידי", "ואידי", "דלא", "קביל", "עליה", "אונסא", "וזולא"]) ∧
    (exemptFromFirstborn true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GentilesInvestmentFlockAndTheFirstborn
