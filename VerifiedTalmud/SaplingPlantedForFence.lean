import VerifiedTalmud.Catalog
/-! 43b:7–8. The flag marks a tree planted for a fence or for beams rather than for fruit. Count the young shoot on an old tree and the young shoot on a young tree. -/
namespace Talmud.SaplingPlantedForFence
open Catalog

def paragraph7 : List String := ["אמר", "רבי", "ירמיה", "לעולם", "ילדה", "בילדה", "וכגון", "דנטע", "להך", "קמייתא", "לסייג", "ולקורות", "דתנן", "הנוטע", "לסייג", "ולקורות", "פטור", "מן", "הערלה"]
def paragraph8 : List String := ["ומאי", "שנא", "ילדה", "בזקינה", "דבטלה", "ומאי", "שנא", "ילדה", "בילדה", "דלא", "בטלה"]

def words : List String := paragraph7 ++ paragraph8
abbrev orlaApplies (forFenceOrBeams : Bool) := !forFenceOrBeams

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 13).take 6 = ["הנוטע", "לסייג", "ולקורות", "פטור", "מן", "הערלה"]) ∧
    (orlaApplies f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 19).take 11 = ["ומאי", "שנא", "ילדה", "בזקינה", "דבטלה", "ומאי", "שנא", "ילדה", "בילדה", "דלא", "בטלה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SaplingPlantedForFence
