import VerifiedTalmud.Catalog
/-! 95a:9. Use the original value under Rabbi Meir’s quoted ruling and nonnegative increases. Compare the amounts used in the objection without resolving the general acquisition question. -/
namespace Talmud.WrongColorAndTheWoolsIncrease
open Catalog

def words : List String := ["ת\"ש", "לצבוע", "לו", "אדום", "וצבעו", "שחור", "שחור", "וצבעו", "אדום", "ר'", "מאיר", "אומר", "נותן", "לו", "דמי", "צמרו", "דמי", "צמרו", "אין", "דמי", "צמרו", "ושבחו", "לא", "ואי", "סלקא", "דעתך", "סבר", "רבי", "מאיר", "שינוי", "אין", "קונה", "דמי", "צמרו", "ושבחו", "בעי", "למיתב", "ליה"]

abbrev compensation (includeGain : Bool) (wool gain : Nat) := wool + if includeGain then gain else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (w g n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 15 = ["לצבוע", "לו", "אדום", "וצבעו", "שחור", "שחור", "וצבעו", "אדום", "ר'", "מאיר", "אומר", "נותן", "לו", "דמי", "צמרו"]) ∧
    (compensation false w (g+n) = compensation false w g) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (w g : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 7 = ["דמי", "צמרו", "אין", "דמי", "צמרו", "ושבחו", "לא"] ∧
     (words.drop 32).take 6 = ["דמי", "צמרו", "ושבחו", "בעי", "למיתב", "ליה"]) ∧
    (compensation false w g ≠ compensation true w g ↔ 0 < g) := by
  refine ⟨by decide, ?_⟩
  simp [compensation]; omega

end Talmud.WrongColorAndTheWoolsIncrease
