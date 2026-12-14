import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 112a:5–6. Count the bill of divorce and the ḥalitza as one act each. Record the direction of the challenge as stated. -/
namespace Talmud.BillAndHalitzaTogether
open Catalog

def paragraph5 : List String := ["אמר", "רבי", "אמי", "צריכה", "חליצה", "עם", "גיטה", "רב", "אשי", "אמר", "התם", "גט", "לזיקתו", "הכא", "גט", "לביאתו"]
def paragraph6 : List String := ["הנהו", "שניהם", "מודים", "דאתו", "לקמיה", "דרבא", "אמר", "להו", "רבא", "חלוצו", "לה", "ושרו", "לה", "תיגרא", "אמר", "ליה", "רב", "שרביא", "לרבא", "והתניא", "צריכה", "גט", "וחליצה", "אמר", "ליה", "אי", "תניא", "תניא"]

def words : List String := paragraph5 ++ paragraph6
abbrev challengedBy (p : Person) : Option Person := if p = «rava» then some «rav-sherevya» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 2 = ["רבי", "אמי"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 34).take 1 = ["לרבא"]) else
  if p = «rav-sherevya» then decide ((words.drop 32).take 2 = ["רב", "שרביא"]) else
  false

theorem textualCase (bill halitza : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 3).take 4 = ["צריכה", "חליצה", "עם", "גיטה"]) ∧
    (bill = 1 → halitza = 1 → bill + halitza = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 30).take 5 = ["אמר", "ליה", "רב", "שרביא", "לרבא"]) ∧
    (challengedBy «rava» = some «rav-sherevya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BillAndHalitzaTogether
