import VerifiedTalmud.Catalog
/-! 17b:7. The first flag marks that a notch would perforate the gullet, the second a knife already examined. A perforation makes the animal a tereifa, so an unexamined knife must be checked. The first flag marks a Torah requirement, the second the Sage’s honor. Showing it is not a Torah law but done for the Sage’s honor. -/
namespace Talmud.ShowingTheKnifeForTheSagesHonor
open Catalog

def words : List String := ["פשיטא", "כיון", "דכי", "נקב", "טריפה", "בעיא", "בדיקה", "לחכם", "קאמרינן", "והאמר", "רבי", "יוחנן", "לא", "אמרו", "להראות", "סכין", "לחכם", "אלא", "מפני", "כבודו", "של", "חכם", "מדרבנן", "וקרא", "אסמכתא", "בעלמא", "הוא"]

abbrev mustCheck (notchPerforates checked : Bool) : Bool := notchPerforates && !checked
abbrev showToSage (torahRequirement honor : Bool) : Bool := torahRequirement || honor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["פשיטא", "כיון", "דכי", "נקב", "טריפה", "בעיא", "בדיקה"]) ∧
    (mustCheck true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 10 = ["לא", "אמרו", "להראות", "סכין", "לחכם", "אלא", "מפני", "כבודו", "של", "חכם"]) ∧
    (showToSage false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShowingTheKnifeForTheSagesHonor
