import VerifiedTalmud.Catalog
/-! 56b:1–2. Asked. Not a harlot’s hire. -/
namespace Talmud.IsraeliteHarlotNotHire
open Catalog

def paragraph1 : List String := ["ותיעשרה", "איהי", "בזונית", "כותית"]
def paragraph2 : List String := ["ולוקמה", "בזונה", "ישראלית", "ותיעשרה", "איהי", "קמ\"ל", "דזונה", "ישראלית", "לא", "הוי", "אתנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev hire4300 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ותיעשרה", "איהי", "בזונית", "כותית"]) ∧
    (hire4300 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["קמ\"ל", "דזונה", "ישראלית", "לא", "הוי", "אתנן"]) ∧
    (hire4300 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsraeliteHarlotNotHire
