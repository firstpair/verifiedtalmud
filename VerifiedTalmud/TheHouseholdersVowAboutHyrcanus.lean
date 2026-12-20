import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 127b:5. Compare the worker’s suggested explanation to the householder’s account of his vow concerning his son Hyrcanus. Model a restriction on all assets while the vow is in force. Assume release restores the use of all the assets in the story. Hold the assets fixed and test whether they cover a proposed payment. -/
namespace Talmud.TheHouseholdersVowAboutHyrcanus
open Catalog

def words : List String := ["א\"ל", "העבודה", "כך", "היה", "הדרתי", "כל", "נכסי", "בשביל", "הורקנוס", "בני", "שלא", "עסק", "בתורה", "וכשבאתי", "אצל", "חבירי", "בדרום", "התירו", "לי", "כל", "נדרי", "ואתה", "כשם", "שדנתני", "לזכות", "המקום", "ידין", "אותך", "לזכות"]
def context127bp4 : List String := ["אמר", "לו", "בשעה", "שאמרת", "לי", "תן", "לי", "שכרי", "ואמרתי", "אין", "לי", "מעות", "במה", "חשדתני", "אמרתי", "שמא", "פרקמטיא", "בזול", "נזדמנה", "לך", "ולקחת", "בהן", "ובשעה", "שאמרת", "לי", "תן", "לי", "בהמה", "ואמרתי", "אין", "לי", "בהמה", "במה", "חשדתני", "אמרתי", "שמא", "מושכרת", "ביד", "אחרים", "בשעה", "שאמרת", "לי", "תן", "לי", "קרקע", "ואמרתי", "לך", "אין", "לי", "קרקע", "במה", "חשדתני", "אמרתי", "שמא", "מוחכרת", "ביד", "אחרים", "היא", "ובשעה", "שאמרתי", "לך", "אין", "לי", "פירות", "במה", "חשדתני", "אמרתי", "שמא", "אינן", "מעושרות", "ובשעה", "שאמרתי", "לך", "אין", "לי", "כרים", "וכסתות", "במה", "חשדתני", "אמרתי", "שמא", "הקדיש", "כל", "נכסיו", "לשמים"]


def accessible (assets : Nat) (underVow released : Bool) :=
  if underVow && !released then 0 else assets

def inPassage (p : Person) : Bool :=
  if p = «hyrcanus-son-of-householder» then decide ((words.drop 8).take 2 = ["הורקנוס", "בני"]) else
  false

theorem unexpectedReason (n : Nat) :
    (inPassage «hyrcanus-son-of-householder» = true ∧
     (context127bp4.drop 80).take 5 = ["שמא", "הקדיש", "כל", "נכסיו", "לשמים"] ∧
     (words.drop 4).take 9 = ["הדרתי", "כל", "נכסי", "בשביל", "הורקנוס", "בני", "שלא", "עסק", "בתורה"]) ∧
    (accessible n true false = 0 ∧ (accessible n true false ≠ accessible n false false ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  simp [accessible] <;> omega

theorem releaseByColleagues (n p : Nat) :
    (inPassage «hyrcanus-son-of-householder» = true ∧
     (words.drop 4).take 6 = ["הדרתי", "כל", "נכסי", "בשביל", "הורקנוס", "בני"] ∧
     (words.drop 13).take 8 = ["וכשבאתי", "אצל", "חבירי", "בדרום", "התירו", "לי", "כל", "נדרי"]) ∧
    ((accessible n true false < p ∧ p ≤ accessible n true true) ↔ 0 < p ∧ p ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [accessible]

end Talmud.TheHouseholdersVowAboutHyrcanus
