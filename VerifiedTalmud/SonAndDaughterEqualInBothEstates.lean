import VerifiedTalmud.Catalog
/-! 122b:12–14. The flags say an unattributed mishna comes first and a dispute follows. In that order the halakha does not follow the unattributed mishna. Son and daughter are equal in the mother’s and the father’s estate; only the firstborn son takes a double portion, and only of the father’s estate. The first flag says the heir is the firstborn, the second that the estate is the father’s. -/
namespace Talmud.SonAndDaughterEqualInBothEstates
open Catalog

def paragraph12 : List String := ["וכי", "תימא", "קא", "סתם", "לן", "כרבי", "יוחנן", "בן", "ברוקא", "סתם", "ואחר", "כך", "מחלוקת", "היא", "וסתם", "ואחר", "כך", "מחלוקת", "אין", "הלכה", "כסתם"]
def paragraph13 : List String := ["ועוד", "מאי", "אלא"]
def paragraph14 : List String := ["אלא", "אמר", "מר", "בר", "רב", "אשי", "הכי", "קאמר", "אחד", "הבן", "ואחד", "הבת", "שוין", "בנכסי", "האם", "ובנכסי", "האב", "אלא", "שהבן", "נוטל", "פי", "שנים", "בנכסי", "האב", "ואינו", "נוטל", "פי", "שנים", "בנכסי", "האם"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev establishesHalakha (unattributedFirst disputeAfter : Bool) : Bool := unattributedFirst && !disputeAfter
abbrev portion (firstborn fathersEstate : Bool) : Nat := if firstborn && fathersEstate then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 5).take 4 = ["כרבי", "יוחנן", "בן", "ברוקא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 25).take 5 = ["אמר", "מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 14).take 7 = ["וסתם", "ואחר", "כך", "מחלוקת", "אין", "הלכה", "כסתם"]) ∧
    (establishesHalakha true true = false ∧ establishesHalakha true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 36).take 12 = ["שוין", "בנכסי", "האם", "ובנכסי", "האב", "אלא", "שהבן", "נוטל", "פי", "שנים", "בנכסי", "האב"]) ∧
    (portion false f = 1 ∧ portion true true = 2 ∧ portion true false = 1) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SonAndDaughterEqualInBothEstates
