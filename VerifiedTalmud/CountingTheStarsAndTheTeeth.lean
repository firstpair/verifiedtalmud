import VerifiedTalmud.Catalog
/-! 39a:5–6. The first flag says the objects keep turning, the second that they are out of sight. Rabban Gamliel set quinces turning in a sieve, which the emperor could not count; the firmament turns in the same way. Rabban Gamliel is taken to be Rabban Gamliel of Yavneh. In the other version Rabban Gamliel asks the emperor to count his teeth, which he must feel for with his hand: what is hidden in his own mouth he does not know, so he cannot claim to know the sky. Only what neither turns nor hides is countable. -/
namespace Talmud.CountingTheStarsAndTheTeeth
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "כופר", "לרבן", "גמליאל", "כתיב", "(תהלים", "קמז,", "ד)", "מונה", "מספר", "לכוכבים", "מאי", "רבותיה", "אנא", "מצינא", "למימנא", "כוכבי", "אייתי", "חבושי", "שדינהו", "בארבילא", "וקא", "מהדר", "להו", "אמר", "ליה", "מנינהו", "א\"ל", "אוקמינהו", "א\"ל", "רקיע", "נמי", "הכי", "הדרא"]
def paragraph6 : List String := ["איכא", "דאמרי", "הכי", "א\"ל", "מני", "לי", "כוכבי", "א\"ל", "אימא", "לי", "ככיך", "ושיניך", "כמה", "הוה", "שדא", "ידיה", "לפומיה", "וקא", "מני", "להו", "א\"ל", "דאיכא", "בפומיך", "לא", "ידעת", "דאיכא", "ברקיעא", "ידעת"]

def words : List String := paragraph5 ++ paragraph6
abbrev countable (rotating hidden : Bool) : Bool := !rotating && !hidden

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 3).take 3 = ["לרבן", "גמליאל", "כתיב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 31).take 4 = ["רקיע", "נמי", "הכי", "הדרא"]) ∧
    (countable true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 56).take 4 = ["דאיכא", "בפומיך", "לא", "ידעת"]) ∧
    (countable false true = false ∧ countable false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingTheStarsAndTheTeeth
