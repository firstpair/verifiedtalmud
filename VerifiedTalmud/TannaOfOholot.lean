import VerifiedTalmud.Catalog
/-! 79a:1. The first flag says the owner nullified the house; the second that it is filled with hay. Without nullification it remains a house. The first flag says the ruling is an anonymous one in Oholot; the second that its tanna is Rabbi Yosei. Rav Huna identifies the tanna as Rabbi Yosei. -/
namespace Talmud.TannaOfOholot
open Catalog

def words : List String := ["לא", "ביטלו", "לא", "אמר", "רב", "הונא", "מאן", "תנא", "אהלות", "רבי", "יוסי", "היא"]

abbrev housePersists (nullified filledWithHay : Bool) : Bool := !nullified
abbrev followsYose (anonymousInOholot tannaIsYose : Bool) : Bool := anonymousInOholot && tannaIsYose

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 3 = ["רבי", "יוסי", "היא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["לא", "ביטלו", "לא"]) ∧
    (housePersists false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 6 = ["מאן", "תנא", "אהלות", "רבי", "יוסי", "היא"]) ∧
    (followsYose true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TannaOfOholot
