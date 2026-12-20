import VerifiedTalmud.Catalog
/-! 30b:5. The objection to Abaye invokes Rav Ḥisda’s statement about Rabbi Neḥunya. Chewing already creates an earlier acquisition even without lifting. Hold the other person’s placement fixed. The easy case permits earlier recovery, while impossibility raises the problem of involuntariness. The reply supposes difficult retrieval with no prior chewing, leaving a possible coincidence at swallowing. -/
namespace Talmud.ChewingAndTheInstantOfLiability
open Catalog

def words : List String := ["סוף", "סוף", "כיון", "דלעסיה", "קנייה", "מתחייב", "בנפשו", "לא", "הוי", "עד", "דבלעה", "כגון", "שתחב", "לו", "לתוך", "בית", "הבליעה", "היכי", "דמי", "אי", "דמצי", "לאהדורה", "ניהדר", "אי", "לא", "מצי", "לאהדורה", "אמאי", "חייב", "לא", "צריכא", "דמצי", "לאהדורה", "ע\"י", "הדחק"]
def context30bp4 : List String := ["ולאביי", "פטור", "והאמר", "רב", "חסדא", "מודה", "ר'", "נחוניא", "בן", "הקנה", "בגונב", "חלבו", "של", "חבירו", "ואכלו", "שהוא", "חייב", "שכבר", "נתחייב", "בגניבה", "קודם", "שבא", "לידי", "איסור", "חלב", "אלמא", "דמעידנא", "דאגביה", "קנייה", "מתחייב", "בנפשו", "לא", "הוה", "עד", "דאכיל", "ליה", "הכא", "נמי", "בעידנא", "דאגביה", "קנייה", "מתחייב", "בנפשו", "לא", "הוי", "עד", "דאכיל", "ליה", "הכא", "במאי", "עסקינן", "כגון", "שתחב", "לו", "חבירו", "לתוך", "פיו"]


inductive Retrieval where
  | easy | difficult | impossible
  deriving DecidableEq
open Retrieval
def coincident (chewed : Bool) (r : Retrieval) :=
  !chewed && r != easy && r != impossible

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context30bp4.drop 3).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-nehunya-b-hakanah» then decide ((context30bp4.drop 7).take 3 = ["נחוניא", "בן", "הקנה"]) else
  if p = «abaye» then decide ((context30bp4.drop 0).take 1 = ["ולאביי"]) else
  false

theorem earlier (r : Retrieval) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     inPassage «abaye» = true ∧
     (context30bp4.drop 51).take 6 = ["כגון", "שתחב", "לו", "חבירו", "לתוך", "פיו"] ∧
     (words.drop 2).take 9 = ["כיון", "דלעסיה", "קנייה", "מתחייב", "בנפשו", "לא", "הוי", "עד", "דבלעה"]) ∧
    (coincident true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem middleCase (c : Bool) (r : Retrieval) :
    ((words.drop 19).take 4 = ["אי", "דמצי", "לאהדורה", "ניהדר"] ∧
     (words.drop 23).take 6 = ["אי", "לא", "מצי", "לאהדורה", "אמאי", "חייב"] ∧
     (words.drop 31).take 4 = ["דמצי", "לאהדורה", "ע\"י", "הדחק"]) ∧
    (coincident c r = true ↔ c = false ∧ r = difficult) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

end Talmud.ChewingAndTheInstantOfLiability
