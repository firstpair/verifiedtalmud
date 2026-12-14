import VerifiedTalmud.Catalog
/-! 4b:2–4. The flag records whether there is a written deed. Rav Naḥman’s suggestion is challenged in the paragraph. The model compares a marking without a deed and a deed without a marking. -/
namespace Talmud.PalmFenceMarking
open Catalog

def paragraph2 : List String := ["הוצא", "אמר", "רב", "נחמן", "סינופי", "יריכי", "מלבר", "וניעבד", "מלגיו", "עביד", "נמי", "חבריה", "מלבר", "ואמר", "דידי", "ודידיה", "הוא", "אי", "הכי", "השתא", "נמי", "גייז", "ושדי", "ליה", "ואמר", "דידי", "ודידיה", "הוא", "משריק", "ליה", "טינא", "השתא", "נמי", "אתי", "חבריה", "וקליף", "ליה", "קילופא", "מידע", "ידיע"]
def paragraph3 : List String := ["אביי", "אמר", "הוצא", "לית", "ליה", "תקנתא", "אלא", "בשטרא:"]
def paragraph4 : List String := ["אבל", "אם", "עשו", "מדעת", "שניהם:", "אמר", "ליה", "רבא", "מפרזיקא", "לרב", "אשי", "לא", "יעשו", "לא", "זה", "ולא", "זה", "אמר", "ליה", "לא", "צריכא", "דקדים", "חד", "מנייהו", "ועבד", "דידיה", "ואי", "לא", "עביד", "חבריה", "אמר", "דידיה", "הוא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev nahmanProof (marked : Bool) := marked
abbrev abayeProof (deed : Bool) := deed

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «abaye» then decide ((words.drop 40).take 1 = ["אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 57).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 42).take 6 = ["הוצא", "לית", "ליה", "תקנתא", "אלא", "בשטרא:"]) ∧
    (abayeProof d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 3 = ["סינופי", "יריכי", "מלבר"]) ∧
    (nahmanProof m ≠ abayeProof d ↔ m ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.PalmFenceMarking
