import VerifiedTalmud.Catalog
/-! 66a:10. The aligned text continues the exchange of Reish Lakish and Rabbi Yoḥanan from the preceding paragraph. Count occurrences in the third marriage alone. Rabbi Yoḥanan’s answer allows variation between occasions. The model follows the three-occurrence presumption in the aligned explanation. -/
namespace Talmud.TheFirstOccurrenceInTheThirdMarriage
open Catalog

def words : List String := ["אמר", "ליה", "ותבדוק", "עצמה", "בביאה", "ראשונה", "של", "בעל", "שלישי", "לפי", "שאין", "כל", "הכחות", "שוות"]

abbrev proposed1335 (n : Nat) := 1 ≤ n
abbrev response1335 (n : Nat) := 3 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["אמר", "ליה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 5 = ["לפי", "שאין", "כל", "הכחות", "שוות"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["ותבדוק", "עצמה", "בביאה", "ראשונה", "של", "בעל", "שלישי"]) ∧
    ((proposed1335 n ∧ ¬ response1335 n) ↔ n = 1 ∨ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold proposed1335 response1335
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 5 = ["לפי", "שאין", "כל", "הכחות", "שוות"]) ∧
    ((¬ response1335 n ∧ response1335 (n+1)) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold response1335
  omega

end Talmud.TheFirstOccurrenceInTheThirdMarriage
