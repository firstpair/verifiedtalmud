import VerifiedTalmud.Catalog
/-! 30a:1–4. Rava states the rule that the one who would take from another must prove his claim. The Gemara removes the contradiction by noting who stands in the property in each case. -/
namespace Talmud.BurdenFollowsPossession
open Catalog

def paragraph1 : List String := ["דא\"ל", "לחבריה", "כל", "נכסי", "דבי", "בר", "סיסין", "מזבינא", "לך", "הואי", "ההיא", "ארעא", "דהוה", "מיקרי", "דבי", "בר", "סיסין", "אמר", "ליה", "הא", "לאו", "דבי", "בר", "סיסין", "היא", "ואיקרויי", "הוא", "דמיקריא", "דבי", "בר", "סיסין", "אתו", "לקמיה", "דרב", "נחמן", "אוקמא", "בידא", "דלוקח", "א\"ל", "רבא", "דינא", "הכי", "המוציא", "מחבירו", "עליו", "הראיה"]
def paragraph2 : List String := ["קשיא", "דרבא", "אדרבא", "קשיא", "דרב", "נחמן", "אדרב", "נחמן"]
def paragraph3 : List String := ["דרבא", "אדרבא", "לא", "קשיא", "התם", "מוכר", "קאי", "בנכסיה", "הכא", "לוקח", "קאי", "בניכסיה"]
def paragraph4 : List String := ["דרב", "נחמן", "אדרב", "נחמן", "נמי", "לא", "קשיא", "כיון", "דאמר", "ליה", "דבי", "בר", "סיסין", "ומיקריא", "דבי", "בר", "סיסין", "עליה", "דידיה", "רמיא", "לגלויי", "דלאו", "דבי", "בר", "סיסין", "היא", "אבל", "הכא", "לא", "יהא", "אלא", "דנקיט", "שטרא", "מי", "לא", "אמרינן", "ליה", "קיים", "שטרך", "וקום", "בניכסי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev burdenOnBuyer (sellerInPossession : Bool) := sellerInPossession

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 1 = ["נחמן"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 4 = ["המוציא", "מחבירו", "עליו", "הראיה"]) ∧
    (burdenOnBuyer s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 58).take 8 = ["התם", "מוכר", "קאי", "בנכסיה", "הכא", "לוקח", "קאי", "בניכסיה"]) ∧
    (burdenOnBuyer a = burdenOnBuyer b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BurdenFollowsPossession
