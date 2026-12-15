import VerifiedTalmud.Catalog
/-! 26b:4. Assume plucked wool is at least as difficult to permit as shed wool in the case under discussion. The same ordering explains why the baraita emphasizes the opposite endpoint. -/
namespace Talmud.ShedAndPluckedWoolAsOppositeTests
open Catalog

def words : List String := ["והאנן", "נשר", "תנן", "תנא", "נשר", "להודיעך", "כחן", "דרבנן", "תנא", "תולש", "להודיעך", "כחו", "דעקביא:"]

abbrev stricter55 (shedAllowed pluckedAllowed : Bool) := pluckedAllowed = true → shedAllowed = true

def inPassage (p : Person) : Bool :=
  if p = «akavyah-b-mahalalel» then decide ((words.drop 12).take 1 = ["דעקביא:"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 3).take 5 = ["תנא", "נשר", "להודיעך", "כחן", "דרבנן"]) ∧
    (stricter55 false p → p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 8).take 5 = ["תנא", "תולש", "להודיעך", "כחו", "דעקביא:"]) ∧
    (stricter55 s true → s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShedAndPluckedWoolAsOppositeTests
