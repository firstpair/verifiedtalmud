import VerifiedTalmud.Catalog
/-! 25a:1–2. Sometimes inhabited. Not a reduction. -/
namespace Talmud.EnclosureReducedByTrees
open Catalog

def paragraph1 : List String := ["מאן", "דשרי", "דהא", "ליכא", "דיורין", "ומאן", "דאסר", "זימנין", "דהוי", "בה", "דיורין", "ואתי", "לטלטולי"]
def paragraph2 : List String := ["קרפף", "יותר", "מבית", "סאתים", "שלא", "הוקף", "לדירה", "ובא", "למעטו", "מיעטו", "באילנות", "לא", "הוי", "מיעוט"]

def words : List String := paragraph1 ++ paragraph2
abbrev reduced4849 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 6 = ["ומאן", "דאסר", "זימנין", "דהוי", "בה", "דיורין"]) ∧
    (reduced4849 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["מיעטו", "באילנות", "לא", "הוי", "מיעוט"]) ∧
    (reduced4849 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnclosureReducedByTrees
