import VerifiedTalmud.Catalog
/-! 29b:9–10. The flags mark Rava’s rule and a claimant who says he was away. Rav Naḥman, against Rava’s rule, made the occupant prove his years of use. The one who seeks to take from another bears the proof, so the occupant need prove nothing whatever the claimant says. -/
namespace Talmud.WhoMustProveThePresumption
open Catalog

def paragraph9 : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "מאי", "בעית", "בהאי", "ביתא", "אמר", "ליה", "מינך", "זבינתיה", "ואכלית", "שני", "חזקה", "א\"ל", "אנא", "בשכוני", "גוואי", "הואי"]
def paragraph10 : List String := ["אתא", "לקמיה", "דרב", "נחמן", "אמר", "ליה", "זיל", "ברור", "אכילתך", "אמר", "ליה", "רבא", "הכי", "דינא", "המוציא", "מחבירו", "עליו", "הראיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev occupantProves (followsRava claimantAway : Bool) := !followsRava && claimantAway

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 21).take 3 = ["לקמיה", "דרב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 29).take 3 = ["אמר", "ליה", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["מינך", "זבינתיה", "ואכלית", "שני", "חזקה"] ∧
     (words.drop 26).take 3 = ["זיל", "ברור", "אכילתך"]) ∧
    (occupantProves false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 4 = ["המוציא", "מחבירו", "עליו", "הראיה"]) ∧
    (occupantProves true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhoMustProveThePresumption
