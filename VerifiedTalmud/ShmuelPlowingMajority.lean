import VerifiedTalmud.Catalog
/-! 46b:3. Restrict to two purchase purposes. Assume independent proof settles the claim for either judge. Only Rav accepts the plowing majority as sufficient in its absence. With no independent proof, adding slaughter purchases removes the distinction exactly when they cover the lead held by plowing purchases. -/
namespace Talmud.ShmuelPlowingMajority
open Catalog

def words : List String := ["רב", "אמר", "הרי", "זה", "מקח", "טעות", "זיל", "בתר", "רובא", "ורובא", "דאינשי", "לרדיא", "הוא", "דזבני", "ושמואל", "אמר", "יכול", "שיאמר", "לו", "לשחיטה", "מכרתיו", "לך", "ולא", "אזלינן", "בתר", "רובא", "כי", "אזלינן", "בתר", "רובא", "באיסורא", "אבל", "בממונא", "לא", "אזלינן", "בתר", "רובא", "אלא", "המוציא", "מחבירו", "עליו", "הראיה"]

def buyerWins (p : Person) (plow slaughter : Nat) (proof : Bool) : Prop := proof = true ∨ (p = «rav» ∧ slaughter < plow)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["ושמואל"]) else
  false

theorem textualCase (a b : Nat) (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 9 = ["רב", "אמר", "הרי", "זה", "מקח", "טעות", "זיל", "בתר", "רובא"] ∧
     (words.drop 14).take 8 = ["ושמואל", "אמר", "יכול", "שיאמר", "לו", "לשחיטה", "מכרתיו", "לך"]) ∧
    ((buyerWins «rav» a b e ∧ ¬ buyerWins «shmuel-(amora)» a b e) ↔ e = false ∧ b < a) := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [buyerWins, show «shmuel-(amora)» ≠ «rav» by decide]

theorem consequence (a b n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 6 = ["אבל", "בממונא", "לא", "אזלינן", "בתר", "רובא"]) ∧
    ((buyerWins «rav» a (b+n) false ↔ buyerWins «shmuel-(amora)» a (b+n) false) ↔ a-b ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [buyerWins, show «shmuel-(amora)» ≠ «rav» by decide] <;> omega

end Talmud.ShmuelPlowingMajority
