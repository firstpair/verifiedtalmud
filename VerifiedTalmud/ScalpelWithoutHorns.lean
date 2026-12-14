import VerifiedTalmud.Catalog
/-! 31a:8–9. The flag records that the blade cuts cleanly without tearing. A needle tears and does not cut. -/
namespace Talmud.ScalpelWithoutHorns
open Catalog

def paragraph8 : List String := ["בד\"א", "בזמן", "שהוליך", "ולא", "הביא", "וכו':", "אמר", "רב", "מנשה", "באיזמל", "שאין", "לו", "קרנים"]
def paragraph9 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "מנשה", "מחטא", "מאי", "אמר", "ליה", "מחטא", "מבזע", "בזע"]

def words : List String := paragraph8 ++ paragraph9
abbrev valid (cuts : Bool) := cuts

def inPassage (p : Person) : Bool :=
  if p = «rav-menashe» then decide ((words.drop 8).take 1 = ["מנשה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-menashe» = true ∧
     (words.drop 9).take 4 = ["באיזמל", "שאין", "לו", "קרנים"]) ∧
    (valid c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-menashe» = true ∧
     (words.drop 26).take 3 = ["מחטא", "מבזע", "בזע"]) ∧
    (valid false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ScalpelWithoutHorns
