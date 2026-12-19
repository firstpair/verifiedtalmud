import VerifiedTalmud.Catalog
/-! 40b:16. Use Abaye’s distinction in this discussion. Fungi count as growing from the ground in the vow example but do not draw nourishment from it in the proposed classification. Replacing growth by nourishment changes the criterion exactly where these two properties come apart. -/
namespace Talmud.GrowthAndNourishmentOfFungi
open Catalog

def words : List String := ["והא", "על", "דבר", "שאין", "גדולו", "מן", "הארץ", "קתני", "תני", "על", "דבר", "שאין", "יונק", "מן", "הארץ:"]

def context40bp15 : List String := ["אמר", "אביי", "מירבא", "רבו", "מארעא", "מינקי", "לא", "ינקי", "מארעא"]
def genericBlessing (revised grows nourished : Bool) :=
  if revised then !nourished else !grows
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context40bp15.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["והא", "על", "דבר", "שאין", "גדולו", "מן", "הארץ", "קתני"]) ∧
    (((context40bp15.drop 2).take 7 = ["מירבא", "רבו", "מארעא", "מינקי", "לא", "ינקי", "מארעא"]) ∧ (genericBlessing false true false = false ∧ genericBlessing true true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 7 = ["תני", "על", "דבר", "שאין", "יונק", "מן", "הארץ:"]) ∧
    (((context40bp15.drop 2).take 7 = ["מירבא", "רבו", "מארעא", "מינקי", "לא", "ינקי", "מארעא"]) ∧ (genericBlessing true g n ≠ genericBlessing false g n ↔ g ≠ n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases n <;> decide

end Talmud.GrowthAndNourishmentOfFungi
