import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:14. Rav Toviya bar Mattana answers Rav Yosef’s inference at 36b:12–14 by challenging the assumption that every case must be listed. In half-dinar units the proposed twelve and a half is twenty-five. A list ending at twenty-five dinars can omit this exact half. This arithmetic alone does not decide the currency question. -/
namespace Talmud.TheUnlistedIntermediateShare
open Catalog

def words : List String := ["א\"ל", "תנא", "כי", "רוכלא", "ליתני", "וליזיל"]

def context36bp12 : List String := ["ההוא", "גברא", "דתקע", "לחבריה", "שלחיה", "רב", "טוביה", "בר", "מתנה", "לקמיה", "דרב", "יוסף", "סלע", "צורי", "תנן", "או", "סלע", "מדינה", "תנן"]
abbrev excluded2036 (exhaustive listed : Bool) := exhaustive && !listed
def inPassage (p : Person) : Bool :=
  if p = «rav-toviya-b-mattana» then decide ((context36bp12.drop 5).take 4 = ["רב", "טוביה", "בר", "מתנה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context36bp12.drop 10).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (e l : Bool) :
    (inPassage «rav-toviya-b-mattana» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 6 = ["א\"ל", "תנא", "כי", "רוכלא", "ליתני", "וליזיל"]) ∧
    (excluded2036 e l ≠ excluded2036 false l ↔ e = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem consequence (n k : Nat) :
    (inPassage «rav-toviya-b-mattana» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 5 = ["תנא", "כי", "רוכלא", "ליתני", "וליזיל"]) ∧
    (n = 2*25 → (2*k = n ↔ k = 25 ∧ 0 < k ∧ k < n)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheUnlistedIntermediateShare
