import VerifiedTalmud.Catalog
/-! 66a:9. Count the occasions with the first husband in order. Rabbi Yoḥanan’s answer denies that the cases are alike. For numbers, inequality means one is smaller. -/
namespace Talmud.ThirdExaminationFingers
open Catalog

def words : List String := ["אמר", "ליה", "ריש", "לקיש", "לרבי", "יוחנן", "ותבדוק", "עצמה", "בביאה", "שלישית", "של", "בעל", "הראשון", "אמר", "ליה", "לפי", "שאין", "כל", "האצבעות", "שוות"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["בביאה", "שלישית", "של", "בעל", "הראשון"]) ∧
    (n = 3 → n - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["לפי", "שאין", "כל", "האצבעות", "שוות"]) ∧
    (a ≠ b → a < b ∨ b < a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirdExaminationFingers
