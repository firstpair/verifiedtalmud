import VerifiedTalmud.Catalog
/-! 128a:6. Compare a test requiring possession as well as suitable feed with one requiring suitability alone. Only suitable food for an animal the person lacks separates them. Require each example to separate the tests independently. This forces possession to be absent in both and suitability present in both, even if the four inputs are initially independent. -/
namespace Talmud.AshiChallengesAmemarOnPossessionAndSuitability
open Catalog

def words : List String := ["אמר", "אמימר", "והוא", "דאית", "ליה", "נעמיות", "אמר", "רב", "אשי", "לאמימר", "אלא", "דקאמר", "ליה", "ר'", "נתן", "לרשב\"ג", "חבילי", "זמורות", "יטלטל", "מפני", "שהוא", "מאכל", "לפילין", "אי", "אית", "ליה", "פילין", "אמאי", "לא", "אלא", "ראוי", "ה\"נ", "ראוי"]

def actual (fit own : Bool) := fit && own

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["רב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 14).take 1 = ["נתן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 15).take 1 = ["לרשב\"ג"]) else
  false

theorem textualCase (f o : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 4 = ["והוא", "דאית", "ליה", "נעמיות"] ∧
     (words.drop 23).take 6 = ["אי", "אית", "ליה", "פילין", "אמאי", "לא"] ∧
     (words.drop 29).take 4 = ["אלא", "ראוי", "ה\"נ", "ראוי"]) ∧
    (actual f o ≠ f ↔ f = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence (f o g p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 3 = ["חבילי", "זמורות", "יטלטל"] ∧
     (words.drop 20).take 3 = ["שהוא", "מאכל", "לפילין"] ∧
     (words.drop 23).take 4 = ["אי", "אית", "ליה", "פילין"]) ∧
    ((actual f o ≠ f ∧ actual g p ≠ g) ↔ f = true ∧ g = true ∧ o = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> cases g <;> cases p <;> decide

end Talmud.AshiChallengesAmemarOnPossessionAndSuitability
