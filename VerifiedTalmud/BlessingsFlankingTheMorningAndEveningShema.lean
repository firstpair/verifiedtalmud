import VerifiedTalmud.Catalog
/-! 11a:24. The pair counts blessings before and after Shema. The morning has two before and one after. The count before Shema stays fixed. The additional blessing follows it, making seven across the two services. -/
namespace Talmud.BlessingsFlankingTheMorningAndEveningShema
open Catalog

def words : List String := ["מתני׳", "בשחר", "מברך", "שתים", "לפניה", "ואחת", "לאחריה", "ובערב", "מברך", "שתים", "לפניה", "ושתים", "לאחריה", "אחת", "ארוכה", "ואחת", "קצרה"]

abbrev counts (evening : Bool) : Nat × Nat := (2, if evening then 2 else 1)
abbrev total (e : Bool) := (counts e).1 + (counts e).2

theorem textualCase  :
    ((words.drop 1).take 6 = ["בשחר", "מברך", "שתים", "לפניה", "ואחת", "לאחריה"]) ∧
    (counts false = (2,1) ∧ total false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ובערב", "מברך", "שתים", "לפניה", "ושתים", "לאחריה"]) ∧
    ((counts true).1 = (counts false).1 ∧ (counts true).2 = (counts false).2 + 1 ∧ total false + total true = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingsFlankingTheMorningAndEveningShema
