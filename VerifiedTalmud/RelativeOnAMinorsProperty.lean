import VerifiedTalmud.Catalog
/-! 40a:3–4. The first flag records that the relative entered with authorization and the second that the owner is a minor. His ruling assumed an adult owner. Once the missing detail is supplied the rule gives the opposite result even for an authorized relative. -/
namespace Talmud.RelativeOnAMinorsProperty
open Catalog

def paragraph3 : List String := ["אהדרוה", "הא", "לקמיה", "דרב", "חסדא", "אמר", "להו", "מי", "דמי", "התם", "ברשות", "נחית", "הכא", "לאו", "ברשות", "נחית", "ועוד", "קטן", "הוא", "ואין", "מורידין", "קרוב", "לנכסי", "קטן"]
def paragraph4 : List String := ["אהדרוה", "לקמיה", "דרבי", "אמי", "אמר", "להו", "לא", "סיימוה", "קמי", "דקטן", "הוא:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayManage (authorized ownerMinor : Bool) := authorized && !ownerMinor

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 1 = ["חסדא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 26).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 9).take 7 = ["התם", "ברשות", "נחית", "הכא", "לאו", "ברשות", "נחית"] ∧
     (words.drop 19).take 5 = ["ואין", "מורידין", "קרוב", "לנכסי", "קטן"]) ∧
    (mayManage a m = true ↔ a = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 30).take 5 = ["לא", "סיימוה", "קמי", "דקטן", "הוא:"]) ∧
    (mayManage true m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RelativeOnAMinorsProperty
