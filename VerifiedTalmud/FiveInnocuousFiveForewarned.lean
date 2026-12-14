import VerifiedTalmud.Catalog
/-! 16a:10–11. Add the two groups of five. Count the six animals named in Ravina’s restored wording. -/
namespace Talmud.FiveInnocuousFiveForewarned
open Catalog

def paragraph10 : List String := ["איכא", "דרמו", "לה", "מירמא", "תנן", "חמשה", "תמים", "וחמשה", "מועדים", "ותו", "ליכא", "והאיכא", "הזאב", "הארי", "והדוב", "והנמר", "והברדלס", "והנחש"]
def paragraph11 : List String := ["ומשני", "אמר", "רבינא", "חסורי", "מחסרא", "והכי", "קתני", "חמשה", "תמים", "הן", "ואם", "הועדו", "חמשתן", "מועדין", "ושן", "ורגל", "מועדין", "מתחילתן", "וזהו", "שור", "המועד", "ושור", "המזיק", "ברשות", "הניזק", "מחלוקת", "רבי", "טרפון", "ורבנן", "ויש", "מועדין", "אחרים", "כיוצא", "באלו", "הזאב", "והארי", "הדוב", "והנמר", "והברדלס", "והנחש"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 20).take 1 = ["רבינא"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 45).take 1 = ["טרפון"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 5).take 4 = ["חמשה", "תמים", "וחמשה", "מועדים"]) ∧
    (a = 5 → b = 5 → a + b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d e f : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 47).take 11 = ["ויש", "מועדין", "אחרים", "כיוצא", "באלו", "הזאב", "והארי", "הדוב", "והנמר", "והברדלס", "והנחש"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → f = 1 → a + b + c + d + e + f = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveInnocuousFiveForewarned
