import VerifiedTalmud.Catalog
/-! 83a:13. Reconstruct the proposed allocation for Rabbi Yehuda under the assumption that the two uses compete for the same term. Check the actual final words identifying the verbal analogy. This locates the proposed reason without reconstructing the unstated parallel verse. -/
namespace Talmud.TheTermReservedForVerbalAnalogy
open Catalog

def words : List String := ["ורבי", "יהודה", "לכפר", "לא", "משמע", "ליה", "מאי", "טעמא", "לאו", "משום", "דמיבעיא", "ליה", "לגזירה", "שוה:"]

abbrev ordinaryUse (available reserved : Bool) := available && !reserved
abbrev purpose := words.drop 12

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ורבי", "יהודה", "לכפר", "לא", "משמע", "ליה"]) ∧
    (ordinaryUse true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["לאו", "משום", "דמיבעיא", "ליה", "לגזירה", "שוה:"]) ∧
    (purpose = ["לגזירה","שוה:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTermReservedForVerbalAnalogy
