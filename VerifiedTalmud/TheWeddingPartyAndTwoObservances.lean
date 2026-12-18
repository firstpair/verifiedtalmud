import VerifiedTalmud.Catalog
/-! 25b:9–10. Rabbi Zeira describes his own practice. The second flag records celebration in the wedding home. This does not impose his practice on others. Apply the baraita to a member of the wedding party. The exemptions leave Shema obligatory. -/
namespace Talmud.TheWeddingPartyAndTwoObservances
open Catalog

def paragraph9 : List String := ["א\"ר", "זירא", "אנא", "אכלי", "בסוכה", "וחדי", "בחופה", "וכ\"ש", "דחדי", "ליבאי", "דקא", "עבידנא", "תרתי"]
def paragraph10 : List String := ["ת\"ר", "חתן", "והשושבינין", "וכל", "בני", "חופה", "פטורין", "מן", "התפלה", "ומן", "התפילין", "וחייבין", "בק\"ש"]

def words : List String := paragraph9 ++ paragraph10
abbrev both1977 (meal celebration : Bool) := meal && celebration
abbrev required1977 (shema _prayer _tefillin : Bool) := shema

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["א\"ר", "זירא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 2).take 11 = ["אנא", "אכלי", "בסוכה", "וחדי", "בחופה", "וכ\"ש", "דחדי", "ליבאי", "דקא", "עבידנא", "תרתי"]) ∧
    (both1977 true c ≠ both1977 false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s p t : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 14).take 12 = ["חתן", "והשושבינין", "וכל", "בני", "חופה", "פטורין", "מן", "התפלה", "ומן", "התפילין", "וחייבין", "בק\"ש"]) ∧
    ((required1977 s p t && !(s && p && t)) = true ↔ s = true ∧ (p = false ∨ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases t <;> decide

end Talmud.TheWeddingPartyAndTwoObservances
