import VerifiedTalmud.Catalog
/-! 48b:6–8. Rank inferior, intermediate and superior from one to three. Assume all grades are available. Consider unsold inferior property before sold property, and separately the inferior grade for an orphan estate. -/
namespace Talmud.QualityOfLandForThreeClaims
open Catalog

def paragraph6 : List String := ["מתני׳", "הניזקין", "שמין", "להן", "בעידית", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית", "ר\"מ", "אומר", "אף", "כתובת", "אשה", "בבינונית"]
def paragraph7 : List String := ["אין", "נפרעין", "מנכסים", "משועבדים", "במקום", "שיש", "נכסי'", "בני", "חורין", "ואפילו", "הן", "זיבורית"]
def paragraph8 : List String := ["אין", "נפרעין", "מנכסי", "יתומין", "אלא", "מן", "הזיבורית"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
inductive Claim where | damage | debt | ketuba deriving DecidableEq
open Claim
abbrev grade (meir : Bool) : Claim → Nat | damage => 3 | debt => 2 | ketuba => if meir then 2 else 1
abbrev collectLien (freeLand : Bool) := !freeLand
abbrev estateGrade (orphan meir : Bool) (c : Claim) := if orphan then 1 else grade meir c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 16 = ["הניזקין", "שמין", "להן", "בעידית", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית", "ר\"מ", "אומר", "אף", "כתובת", "אשה", "בבינונית"]) ∧
    (grade false damage > grade false debt ∧ grade false debt > grade false ketuba ∧ grade true debt = grade true ketuba ∧ grade true damage = grade false damage) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 12 = ["אין", "נפרעין", "מנכסים", "משועבדים", "במקום", "שיש", "נכסי'", "בני", "חורין", "ואפילו", "הן", "זיבורית"] ∧
     (words.drop 29).take 7 = ["אין", "נפרעין", "מנכסי", "יתומין", "אלא", "מן", "הזיבורית"]) ∧
    (collectLien true = false ∧ estateGrade true m debt < grade m debt) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.QualityOfLandForThreeClaims
