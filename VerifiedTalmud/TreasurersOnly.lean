import VerifiedTalmud.Catalog
/-! 32b:1–3. Treasurers. For misuse. -/
namespace Talmud.TreasurersOnly
open Catalog

def paragraph1 : List String := ["גזברין", "בלבד"]
def paragraph2 : List String := ["(לעולם", "רבנן)", "וקרא", "למעילה", "דאתא"]
def paragraph3 : List String := ["למעילה", "למה", "ליה", "קרא", "קדשי", "קדשים", "כתיב", "ביה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev treasurers5495 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["גזברין", "בלבד"]) ∧
    (treasurers5495 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["וקרא", "למעילה", "דאתא"]) ∧
    (treasurers5495 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreasurersOnly
