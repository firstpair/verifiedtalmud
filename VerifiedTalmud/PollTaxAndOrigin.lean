import VerifiedTalmud.Catalog
/-! 17a:6. Code places as numbers. Ulla treats the place where the tax is paid as the place one belongs to. Assume the two towns are distinct. Rav Hamnuna, the subject of the exchange, is not identified among his namesakes. -/
namespace Talmud.PollTaxAndOrigin
open Catalog

def words : List String := ["יתיב", "רב", "המנונא", "קמיה", "דעולא", "וקא", "הוי", "בשמעתא", "אמר", "מה", "גברא", "ומה", "גברא", "אי", "לאו", "דהרפניא", "מאתיה", "אכסיף", "א\"ל", "כסף", "גלגלתא", "להיכא", "יהבת", "א\"ל", "לפום", "נהרא", "א\"ל", "א\"כ", "מפום", "נהרא", "את"]

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 4).take 1 = ["דעולא"]) else
  false

theorem textualCase (h t p : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 19).take 4 = ["כסף", "גלגלתא", "להיכא", "יהבת"] ∧
     (words.drop 24).take 2 = ["לפום", "נהרא"]) ∧
    (h = t → t = p → h = p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h p r : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 13).take 4 = ["אי", "לאו", "דהרפניא", "מאתיה"]) ∧
    (h = p → p ≠ r → h ≠ r) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PollTaxAndOrigin
