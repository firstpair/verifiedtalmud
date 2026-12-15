import VerifiedTalmud.Catalog
/-! 5a:7. The number counts tribes that sinned. On Rabbi Meir’s view, for seven tribes the court brings a bull for them and they are exempt. The number codes what “congregation” means: 1 the court, 2 the public. By the analogy with “congregation” above, below too it means the court and not the public. -/
namespace Talmud.SevenTribesAndTheCourtsBull
open Catalog

def words : List String := ["רבי", "מאיר", "אומר", "ז'", "שבטים", "שחטאו", "ב\"ד", "מביאין", "על", "ידיהם", "פר", "והן", "פטורין", "נאמר", "קהל", "למטה", "ונאמר", "קהל", "למעלה", "מה", "קהל", "האמור", "למעלה", "ב\"ד", "ולא", "צבור", "אף", "קהל", "האמור", "למטה", "ב\"ד", "ולא", "צבור"]

abbrev courtBrings (sage : Person) (tribes : Nat) : Bool := decide (sage = «rabbi-meir») && decide (7 ≤ tribes)
abbrev meaning (analogyFromAbove : Bool) : Nat := if analogyFromAbove then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 6 = ["מביאין", "על", "ידיהם", "פר", "והן", "פטורין"]) ∧
    (courtBrings «rabbi-meir» 7 = true ∧ courtBrings «rabbi-meir» 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 4 = ["מה", "קהל", "האמור", "למעלה"]) ∧
    (meaning true = 1 ∧ meaning false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenTribesAndTheCourtsBull
