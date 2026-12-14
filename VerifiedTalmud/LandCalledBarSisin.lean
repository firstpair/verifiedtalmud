import VerifiedTalmud.Catalog
/-! 159b:10–11. The flags record that the parcel is called by that name and that the seller proves it is not really bar Sisin’s. The flags record that the party claims from another and that he is in possession. Rava treats the buyer as the claimant. -/
namespace Talmud.LandCalledBarSisin
open Catalog

def paragraph10 : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "נכסי", "דבר", "סיסין", "מזבנינא", "לך", "הואי", "חדא", "ארעא", "דהוה", "מיקריא", "דבי", "בר", "סיסין", "אמר", "ליה", "הא", "לאו", "דבי", "בר", "סיסין", "היא", "ואיקרויי", "הוא", "דמיקריא", "דבי", "בר", "סיסין"]
def paragraph11 : List String := ["אתא", "לקמיה", "דרב", "נחמן", "אוקמה", "בידא", "דלוקח", "אמר", "ליה", "רבא", "לרב", "נחמן", "דינא", "הכי", "המוציא", "מחבירו", "עליו", "הראיה", "ורמי", "דרבא", "אדרבא", "ודרב", "נחמן", "אדרב", "נחמן"]

def words : List String := paragraph10 ++ paragraph11
abbrev buyerHolds (calledBarSisin sellerProves : Bool) := calledBarSisin && !sellerProves
abbrev mustProve (claimant inPossession : Bool) := claimant && !inPossession

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 4 = ["לקמיה", "דרב", "נחמן", "אוקמה"]) else
  if p = «rava» then decide ((words.drop 38).take 5 = ["אמר", "ליה", "רבא", "לרב", "נחמן"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 9 = ["הא", "לאו", "דבי", "בר", "סיסין", "היא", "ואיקרויי", "הוא", "דמיקריא"]) ∧
    (buyerHolds c p = true ↔ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (c i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 4 = ["המוציא", "מחבירו", "עליו", "הראיה"]) ∧
    (mustProve c i = true ↔ c = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.LandCalledBarSisin
