import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14b:18. The mother of the sons of Rokhel is identified by family relationship. The report places her illness before the instruction whose object is supplied on 15a. The continuation on 15a reports fulfillment of the gift of a brooch to her daughter and an objection that the family was exceptional. Model only the proposed use of this incident as ordinary precedent. -/
namespace Talmud.TheBroochInstructionAndItsScope
open Catalog

def words : List String := ["אמרו", "לו", "מעשה", "באמן", "של", "בני", "רוכל", "שהיתה", "חולה", "ואמרה", "תינתן"]

abbrev precedent169 (fulfilled exceptional : Bool) := fulfilled && !exceptional

def inPassage (p : Person) : Bool :=
  if p = «mother-of-the-sons-of-rokhel» then decide ((words.drop 3).take 4 = ["באמן", "של", "בני", "רוכל"]) else
  false

theorem textualCase  :
    (inPassage «mother-of-the-sons-of-rokhel» = true ∧
     (words.drop 2).take 9 = ["מעשה", "באמן", "של", "בני", "רוכל", "שהיתה", "חולה", "ואמרה", "תינתן"]) ∧
    ((words.drop 3).take 4 = ["באמן","של","בני","רוכל"] ∧ words.drop 7 = ["שהיתה","חולה","ואמרה","תינתן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «mother-of-the-sons-of-rokhel» = true ∧
     (words.drop 7).take 4 = ["שהיתה", "חולה", "ואמרה", "תינתן"]) ∧
    (precedent169 true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheBroochInstructionAndItsScope
