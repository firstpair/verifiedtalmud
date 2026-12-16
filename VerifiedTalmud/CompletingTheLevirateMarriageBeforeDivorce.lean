import VerifiedTalmud.Catalog
/-! 45b:1. Rav introduces this reading at the end of 45a. Completion denotes full levirate marriage after majority in the previously described case. In the comparison on 45a an incomplete acquisition leaves a levirate bond alongside the need for a bill. -/
namespace Talmud.CompletingTheLevirateMarriageBeforeDivorce
open Catalog

def words : List String := ["לכשיגדיל", "יבעול", "ויתן", "גט"]

abbrev released760 (adult completed get halitza : Bool) := adult && get && (completed || halitza)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["לכשיגדיל", "יבעול", "ויתן", "גט"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["לכשיגדיל", "יבעול", "ויתן", "גט"]) ∧
    (released760 a c true false = true ↔ a = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (c g : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["לכשיגדיל", "יבעול", "ויתן", "גט"]) ∧
    (released760 true c g true ≠ released760 true c g false ↔ c = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

end Talmud.CompletingTheLevirateMarriageBeforeDivorce
