import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:3–4. The objection assumes the people forming the partition understood their role. The answer denies awareness while retaining participation. He organized the group but stood outside the count. For someone excluded from the count, awareness cannot establish membership. -/
namespace Talmud.HisdaOutsideTheCount
open Catalog

def paragraph3 : List String := ["והא", "דרבי", "נחמיה", "בריה", "דרבי", "חנילאי", "לדעת", "הוה", "שלא", "מדעת", "הוה"]
def paragraph4 : List String := ["רב", "חסדא", "מיהא", "לדעת", "הוה", "רב", "חסדא", "שלא", "מן", "המנין", "הוה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev knowingParticipant (aware counted : Bool) := aware && counted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemya-son-of-rabbi-hanilai» then decide ((words.drop 1).take 5 = ["דרבי", "נחמיה", "בריה", "דרבי", "חנילאי"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemya-son-of-rabbi-hanilai» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 6).take 5 = ["לדעת", "הוה", "שלא", "מדעת", "הוה"]) ∧
    (knowingParticipant true true = true ∧ knowingParticipant false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-nehemya-son-of-rabbi-hanilai» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 5 = ["רב", "חסדא", "מיהא", "לדעת", "הוה"] ∧
     (words.drop 16).take 6 = ["רב", "חסדא", "שלא", "מן", "המנין", "הוה:"]) ∧
    (knowingParticipant a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HisdaOutsideTheCount
