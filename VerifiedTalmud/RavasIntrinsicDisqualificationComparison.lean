import VerifiedTalmud.Catalog
/-! 17a:14. The comparison class is represented by the nonkosher animal with an inherent disqualification. Keep the proposed distinction prior to the next objection. The other case is the blemish classified here as a deficiency. -/
namespace Talmud.RavasIntrinsicDisqualificationComparison
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "כבהמה", "טמאה", "מה", "בהמה", "טמאה", "פסול", "הגוף", "אף", "כל", "פסול", "הגוף", "לאפוקי", "בעל", "מום", "דפסול", "חסרון", "נינהו"]

inductive Reason where | inherent | deficiency deriving DecidableEq
abbrev reason (blemished : Bool) := if blemished then Reason.deficiency else Reason.inherent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 11 = ["כבהמה", "טמאה", "מה", "בהמה", "טמאה", "פסול", "הגוף", "אף", "כל", "פסול", "הגוף"]) ∧
    (reason false = .inherent) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["לאפוקי", "בעל", "מום", "דפסול", "חסרון", "נינהו"]) ∧
    (reason b ≠ reason false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavasIntrinsicDisqualificationComparison
