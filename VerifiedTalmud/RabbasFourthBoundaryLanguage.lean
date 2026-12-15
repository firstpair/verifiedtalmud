import VerifiedTalmud.Catalog
/-! 62b:12–13. Measure area by seed capacity in kav. Write the whole field as twice an integral half. Assume room for the nine-kav plot. Abaye’s challenge is followed by silence. Treat equal halves as the listeners’ inference rather than a stated concession. -/
namespace Talmud.RabbasFourthBoundaryLanguage
open Catalog

def paragraph12 : List String := ["ואמר", "רבה", "מצר", "ארעא", "דמינה", "פלגא", "פלגא", "מצר", "ארעא", "דמינה", "פסיקא", "ט'", "קבין"]
def paragraph13 : List String := ["א\"ל", "אביי", "מאי", "שנא", "הכי", "ומ\"ש", "הכי", "אישתיק", "סבור", "מינה", "אידי", "ואידי", "פלגא"]

def words : List String := paragraph12 ++ paragraph13
abbrev sale (same explicitHalf : Bool) (half : Nat) := if same || explicitHalf then half else 9

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["מצר", "ארעא", "דמינה", "פלגא", "פלגא"] ∧
     (words.drop 7).take 6 = ["מצר", "ארעא", "דמינה", "פסיקא", "ט'", "קבין"]) ∧
    (sale false true h = sale false false h ↔ 2*h = 18) := by
  refine ⟨by decide, ?_⟩
  simp [sale] <;> omega

theorem consequence (e : Bool) (h : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 8 = ["א\"ל", "אביי", "מאי", "שנא", "הכי", "ומ\"ש", "הכי", "אישתיק"] ∧
     (words.drop 21).take 5 = ["סבור", "מינה", "אידי", "ואידי", "פלגא"]) ∧
    (sale false e h ≠ sale true e h ↔ e = false ∧ h ≠ 9) := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [sale,ne_comm]

end Talmud.RabbasFourthBoundaryLanguage
