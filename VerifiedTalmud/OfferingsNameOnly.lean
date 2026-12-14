import VerifiedTalmud.Catalog
/-! 110a:16–17. The verse cited by Rav Adda bar Ahava pairs increase of goods with increase of those who eat them. The statement is a plain order fact about such increases. The flags mark use of each of the two other names. Only the four-letter name appears. -/
namespace Talmud.OfferingsNameOnly
open Catalog

def paragraph16 : List String := ["רב", "אדא", "בר", "אהבה", "אמר", "מהכא", "(קהלת", "ה,", "י)", "ברבות", "הטובה", "רבו", "אוכליה", "ומה", "כשרון", "לבעליו:"]
def paragraph17 : List String := ["תניא", "אמר", "רבי", "שמעון", "בן", "עזאי", "בוא", "וראה", "מה", "כתיב", "בפרשת", "קרבנות", "שלא", "נאמר", "בהן", "לא", "אל", "ולא", "אלהים", "אלא", "ה'", "שלא", "ליתן", "פתחון", "פה", "לבעל", "דין", "לחלוק"]

def words : List String := paragraph16 ++ paragraph17
abbrev onlyTetragrammaton (el elohim : Bool) := !el && !elohim

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(ii)» then decide ((words.drop 1).take 3 = ["אדא", "בר", "אהבה"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 19).take 3 = ["שמעון", "בן", "עזאי"]) else
  false

theorem textualCase (a b k : Nat) :
    (inPassage «rav-adda-b-ahavah-(ii)» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 9).take 4 = ["ברבות", "הטובה", "רבו", "אוכליה"]) ∧
    (a ≤ b → a + k ≤ b + k) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e g : Bool) :
    (inPassage «rav-adda-b-ahavah-(ii)» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 28).take 8 = ["שלא", "נאמר", "בהן", "לא", "אל", "ולא", "אלהים", "אלא"]) ∧
    (onlyTetragrammaton e g = true ↔ e = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases g <;> decide

end Talmud.OfferingsNameOnly
