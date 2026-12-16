import VerifiedTalmud.Catalog
/-! 9a:15. The feminine possessive for what she had becomes a masculine singular in the general statement. Both appear once. Count the desired and previously held items separately. Refusal alone leaves the holding intact. The maxim gives a distinct outcome exactly when something was held. -/
namespace Talmud.TwoLossesInTheSotaMaxim
open Catalog

def words : List String := ["תנו", "רבנן", "סוטה", "נתנה", "עיניה", "במי", "שאינו", "ראוי", "לה", "מה", "שביקשה", "לא", "ניתן", "לה", "ומה", "שבידה", "נטלוהו", "ממנה", "שכל", "הנותן", "עיניו", "במה", "שאינו", "שלו", "מה", "שמבקש", "אין", "נותנין", "לו", "ומה", "שבידו", "נוטלין", "הימנו"]

abbrev loss158 (desired held : Nat) := (desired - desired, held - held)

theorem textualCase  :
    ((words.drop 9).take 9 = ["מה", "שביקשה", "לא", "ניתן", "לה", "ומה", "שבידה", "נטלוהו", "ממנה"] ∧
     (words.drop 24).take 9 = ["מה", "שמבקש", "אין", "נותנין", "לו", "ומה", "שבידו", "נוטלין", "הימנו"]) ∧
    ((words.filter (· == "שבידה")).length = 1 ∧ (words.filter (· == "שבידו")).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d h : Nat) :
    ((words.drop 24).take 9 = ["מה", "שמבקש", "אין", "נותנין", "לו", "ומה", "שבידו", "נוטלין", "הימנו"]) ∧
    (loss158 d h ≠ (0,h) ↔ 0 < h) := by
  refine ⟨by decide, ?_⟩
  simp [loss158, Ne, Nat.pos_iff_ne_zero, eq_comm]

end Talmud.TwoLossesInTheSotaMaxim
