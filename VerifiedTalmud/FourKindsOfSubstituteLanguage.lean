import VerifiedTalmud.Catalog
/-! 2a:1, 2a:2. Hold the other requirements of speech and intent fixed and model recognized substitutes. The rule does not identify every informal expression as a recognized substitute. Keep the effect of each recognized expression in its own category. In particular the next discussion distinguishes a restriction upon an object from one upon the speaker. -/
namespace Talmud.FourKindsOfSubstituteLanguage
open Catalog

def paragraph1 : List String := ["מתני׳", "כל", "כינויי", "נדרים", "כנדרים"]
def paragraph2 : List String := ["וחרמים", "כחרמים", "ושבועות", "כשבועות", "ונזירות", "כנזירות"]
def context2bp3 : List String := ["וליתני", "כינוי", "שבועות", "בתר", "נדרים", "איידי", "דתנא", "נדרים", "דמיתסר", "חפצא", "עליה", "תנא", "נמי", "חרמים", "דמיתסר", "חפצא", "עליה", "לאפוקי", "שבועה", "דקאסר", "נפשיה", "מן", "חפצא"]
def words : List String := paragraph1 ++ paragraph2

inductive Kind where
  | vow | dedication | oath | nazir
  deriving DecidableEq
def effect (intended : Kind) (recognized : Bool) : Option Kind :=
  if recognized then some intended else none

theorem equivalent (r : Bool) :
    ((context2bp3.drop 7).take 4 = ["נדרים", "דמיתסר", "חפצא", "עליה"] ∧
     (words.drop 1).take 4 = ["כל", "כינויי", "נדרים", "כנדרים"]) ∧
    (effect .vow r = some .vow ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem preservesKind (a b : Kind) :
    ((context2bp3.drop 7).take 4 = ["נדרים", "דמיתסר", "חפצא", "עליה"] ∧
     (context2bp3.drop 18).take 5 = ["שבועה", "דקאסר", "נפשיה", "מן", "חפצא"] ∧
     (words.drop 5).take 6 = ["וחרמים", "כחרמים", "ושבועות", "כשבועות", "ונזירות", "כנזירות"]) ∧
    (effect a true = effect b true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [effect]

end Talmud.FourKindsOfSubstituteLanguage
