import VerifiedTalmud.Catalog
/-! 22b:18. In the dispute involving Rav Ḥisda, restarting requires repeating exactly the portion already recited. The paragraph leaves the speakers unassigned. For an interruption within the prayer, restarting and resuming require the same amount of recitation only at the beginning. -/
namespace Talmud.TwoWaysToResumePrayer
open Catalog

def words : List String := ["ת\"ר", "היה", "עומד", "בתפלה", "ומים", "שותתין", "על", "ברכיו", "פוסק", "עד", "שיכלו", "המים", "וחוזר", "ומתפלל", "להיכן", "חוזר", "רב", "חסדא", "ורב", "המנונא", "חד", "אמר", "חוזר", "לראש", "וחד", "אמר", "למקום", "שפסק"]

def remaining (total said : Nat) (restart : Bool) := if restart then total else total - said

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 16).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (total said : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 20).take 8 = ["חד", "אמר", "חוזר", "לראש", "וחד", "אמר", "למקום", "שפסק"]) ∧
    (said ≤ total → remaining total said true = remaining total said false + said) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  simp
  omega

theorem consequence (total said : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 2 = ["להיכן", "חוזר"] ∧
     (words.drop 26).take 2 = ["למקום", "שפסק"]) ∧
    (said ≤ total → (remaining total said true = remaining total said false ↔ said = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  simp
  omega

end Talmud.TwoWaysToResumePrayer
