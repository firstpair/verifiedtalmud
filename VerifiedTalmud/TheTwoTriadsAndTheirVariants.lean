import VerifiedTalmud.Catalog
/-! 113b:8–9. Treat the two alternative reports separately. Count categories in the text without adopting the generalizations as descriptions of people. Compare only the enumerated labels. The priests in the first list are the group called ḥaverin. -/
namespace Talmud.TheTwoTriadsAndTheirVariants
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "שלשה", "שונאין", "זה", "את", "זה", "אלו", "הן", "הכלבים", "והתרנגולין", "והחברין", "וי\"א", "אף", "הזונות", "וי\"א", "אף", "תלמידי", "חכמים", "שבבבל"]
def paragraph9 : List String := ["ת\"ר", "שלשה", "אוהבין", "זה", "את", "זה", "אלו", "הן", "הגרים", "ועבדים", "ועורבין"]

def words : List String := paragraph8 ++ paragraph9
inductive GroupKind where | dogs | roosters | priests | sexWorkers | scholars | converts | servants | ravens deriving DecidableEq
open GroupKind
abbrev firstList : List GroupKind := [dogs,roosters,priests]
abbrev secondList : List GroupKind := [converts,servants,ravens]
abbrev version (g : GroupKind) := firstList ++ [g]

theorem textualCase  :
    ((words.drop 2).take 5 = ["שלשה", "שונאין", "זה", "את", "זה"] ∧
     (words.drop 9).take 3 = ["הכלבים", "והתרנגולין", "והחברין"] ∧
     (words.drop 12).take 8 = ["וי\"א", "אף", "הזונות", "וי\"א", "אף", "תלמידי", "חכמים", "שבבבל"]) ∧
    (firstList.length = 3 ∧ (version sexWorkers).length = 4 ∧ (version scholars).length = 4 ∧ version sexWorkers ≠ version scholars) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : GroupKind) :
    ((words.drop 21).take 10 = ["שלשה", "אוהבין", "זה", "את", "זה", "אלו", "הן", "הגרים", "ועבדים", "ועורבין"]) ∧
    (g ∈ secondList → g ∉ version sexWorkers ∧ g ∉ version scholars) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheTwoTriadsAndTheirVariants
