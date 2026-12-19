import VerifiedTalmud.Catalog
/-! 65a:1. Mordekhai. Opens matters; seventy languages. -/
namespace Talmud.PetachiahIsMordekhai
open Catalog

def words : List String := ["והיינו", "דתנן", "פתחיה", "על", "הקינין", "זה", "מרדכי", "למה", "נקרא", "שמו", "פתחיה", "פותח", "דברים", "ודורשן", "ויודע", "בשבעים", "לשון"]

abbrev languages4019 : Nat := 70

def inPassage (p : Person) : Bool :=
  if p = «petachiah» then decide ((words.drop 2).take 1 = ["פתחיה"]) else
  if p = «mordekhai» then decide ((words.drop 6).take 1 = ["מרדכי"]) else
  false

theorem textualCase  :
    (inPassage «petachiah» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 2).take 5 = ["פתחיה", "על", "הקינין", "זה", "מרדכי"]) ∧
    (languages4019 = 70) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «petachiah» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 11).take 6 = ["פותח", "דברים", "ודורשן", "ויודע", "בשבעים", "לשון"]) ∧
    (languages4019 = 70) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PetachiahIsMordekhai
