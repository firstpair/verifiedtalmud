import VerifiedTalmud.Catalog
/-! 87a:1–2. The first view: at the second midnight; Rav Ḥisda: at dawn after the first night. Flags: dawn has passed; the second midnight has passed; Rav Ḥisda’s view. If midnight, which does not disqualify by being left overnight, causes consumption, then dawn, which does, surely does. The flags mark that the weaker time causes consumption and that the stronger has the additional effect. The school of Rav (בי רב) is not a person and is left unnamed. -/
namespace Talmud.DawnConsumesTheLimbs
open Catalog

def paragraph1 : List String := ["חצות", "שני", "עוכלתן", "רב", "חסדא", "אמר", "עמוד", "השחר", "עוכלתן"]
def paragraph2 : List String := ["אמרי", "בי", "רב", "מאי", "טעמא", "דרב", "חסדא", "ומה", "חצות", "שאין", "עושה", "לינה", "עושה", "עיכול", "עמוד", "השחר", "שעושה", "לינה", "אינו", "דין", "שעושה", "עיכול"]

def words : List String := paragraph1 ++ paragraph2
abbrev consumed (dawnPassed secondMidnight hisda : Bool) : Bool := secondMidnight || (hisda && dawnPassed)
abbrev aFortiori (weakerDoes strongerHasMore : Bool) : Bool := weakerDoes && strongerHasMore

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 3 = ["רב", "חסדא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 6 = ["רב", "חסדא", "אמר", "עמוד", "השחר", "עוכלתן"]) ∧
    (consumed true false true = true ∧ consumed true false false = false ∧ consumed true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 16).take 7 = ["ומה", "חצות", "שאין", "עושה", "לינה", "עושה", "עיכול"]) ∧
    (aFortiori true true = true ∧ aFortiori false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DawnConsumesTheLimbs
