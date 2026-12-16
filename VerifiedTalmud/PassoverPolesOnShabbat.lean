import VerifiedTalmud.Catalog
/-! 123b:16. One end rests on each person’s shoulder. The second field counts participants. The mishna continues on 124a with reciprocal use of hands. The number remains two. The catalog follows the tannaitic reading of Rabbi Elazar. -/
namespace Talmud.PassoverPolesOnShabbat
open Catalog

def words : List String := ["מקלות", "דתנן", "מקלות", "דקין", "חלקין", "היו", "שם", "ומניחו", "על", "כתפו", "ועל", "כתף", "חבירו", "ותולה", "ומפשיט", "(אמר)", "רבי", "אלעזר", "ארבעה", "עשר", "שחל", "להיות", "בשבת", "מניח"]

abbrev support126 (sabbath : Bool) := if sabbath then ("hands",2) else ("pole",2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 16).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 7).take 6 = ["ומניחו", "על", "כתפו", "ועל", "כתף", "חבירו"]) ∧
    (support126 false = ("pole",2)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 16).take 8 = ["רבי", "אלעזר", "ארבעה", "עשר", "שחל", "להיות", "בשבת", "מניח"]) ∧
    ((support126 s).2 = 2 ∧ ((support126 s).1 = "hands" ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PassoverPolesOnShabbat
