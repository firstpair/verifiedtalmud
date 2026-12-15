import VerifiedTalmud.Catalog
/-! 22a:7. The upper owner, where the roots emerge. Numbers identify the garden owners. The choice is restricted to the two views quoted. He assigns them to the lower owner, into whose airspace the plants grow. The assignments differ exactly when the owners differ. -/
namespace Talmud.VegetablesBetweenTerracedGardens
open Catalog

def words : List String := ["ובדאשרוש", "לא", "פליגי", "והתנן", "שתי", "גנות", "זו", "על", "גב", "זו", "וירק", "בינתים", "ר\"מ", "אומר", "של", "עליון", "ר'", "יהודה", "אומר", "של", "תחתון"]

abbrev upperOwner (p : Person) := decide (p = «rabbi-meir»)
abbrev award (p : Person) (upper lower : Nat) := if upperOwner p then upper else lower

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (u l : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 4 = ["ר\"מ", "אומר", "של", "עליון"]) ∧
    (award «rabbi-meir» u l = u) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (u l : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["ר'", "יהודה", "אומר", "של", "תחתון"]) ∧
    (award «rabbi-yehudah-b-ilai» u l = l ∧ (award «rabbi-meir» u l ≠ award «rabbi-yehudah-b-ilai» u l ↔ u ≠ l)) := by
  refine ⟨by decide, ?_⟩
  change l = l ∧ (u ≠ l ↔ u ≠ l); simp

end Talmud.VegetablesBetweenTerracedGardens
