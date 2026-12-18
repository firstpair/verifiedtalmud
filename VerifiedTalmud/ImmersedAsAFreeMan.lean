import VerifiedTalmud.Catalog
/-! 46a:1. Only the slave’s labor; the flag says whether the slave immersed first. He cancels the lien and goes free. -/
namespace Talmud.ImmersedAsAFreeMan
open Catalog

def words : List String := ["עובד", "כוכבים", "גופא", "לא", "קני", "ליה", "מאי", "דקני", "ליה", "הוא", "דמקני", "ליה", "לישראל", "וכיון", "דקדם", "וטבל", "לשם", "בן", "חורין", "אפקעיה", "לשעבודיה"]

abbrev free2481 (immersedFirst : Bool) : Bool := immersedFirst

theorem textualCase  :
    ((words.drop 0).take 6 = ["עובד", "כוכבים", "גופא", "לא", "קני", "ליה"]) ∧
    (free2481 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 8 = ["וכיון", "דקדם", "וטבל", "לשם", "בן", "חורין", "אפקעיה", "לשעבודיה"]) ∧
    (free2481 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersedAsAFreeMan
