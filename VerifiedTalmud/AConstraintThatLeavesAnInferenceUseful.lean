import VerifiedTalmud.Catalog
/-! 18b:8. For Rabbi Tarfon’s inference from horn in public, keep recovery limited to the damaging animal. Doubling the nominal half-damage award still increases collection exactly when there is room above a positive half. Distinguish retaining the source of payment from retaining the half-damage ceiling too. The latter uniformly restores the original recovery, explaining the reply about an inference that would be defeated. -/
namespace Talmud.AConstraintThatLeavesAnInferenceUseful
open Catalog

def words : List String := ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]

def context18bp6 : List String := ["אימור", "דשמעת", "ליה", "לר'", "טרפון", "נזק", "שלם", "מגופו", "מי", "שמעת", "ליה"]
def context18bp7 : List String := ["אין", "מהיכא", "מייתי", "לה", "מקרן", "מרשות", "הרבים"]
def context18bp10 : List String := ["כי", "לית", "ליה", "דיו", "היכא", "דמפריך", "קל", "וחומר", "היכא", "דלא", "מפריך", "ק\"ו", "אית", "ליה", "דיו"]
def recovery (full body : Bool) (half value : Nat) :=
  let award := if full then 2 * half else half
  if body then min award value else award
def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((context18bp6.drop 3).take 2 = ["לר'", "טרפון"]) else
  false

theorem textualCase (h v : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 0).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (((context18bp6.drop 5).take 6 = ["נזק", "שלם", "מגופו", "מי", "שמעת", "ליה"] ∧ (context18bp7.drop 4).take 3 = ["מקרן", "מרשות", "הרבים"]) ∧ (recovery false true h v < recovery true true h v ↔ 0 < h ∧ h < v)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [recovery]
  omega

theorem consequence (h v : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 0).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (((context18bp7.drop 4).take 3 = ["מקרן", "מרשות", "הרבים"] ∧ (context18bp10.drop 4).take 11 = ["היכא", "דמפריך", "קל", "וחומר", "היכא", "דלא", "מפריך", "ק\"ו", "אית", "ליה", "דיו"]) ∧ (min (recovery true true h v) h = recovery false true h v)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [recovery]
  omega

end Talmud.AConstraintThatLeavesAnInferenceUseful
