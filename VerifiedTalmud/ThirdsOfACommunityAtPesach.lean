import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 80b:2–3. One third each are zavim, pure and impure from a corpse. On the first Pesaḥ the zavim count with the pure, so the corpse-impure third is a minority. On the second Pesaḥ the zavim count with the corpse-impure, so two thirds form a majority, and a majority is not deferred to the second Pesaḥ. Hence Rav Mani bar Patish rules that they perform neither. -/
namespace Talmud.ThirdsOfACommunityAtPesach
open Catalog

def paragraph2 : List String := ["איתמר", "היו", "שלישיתן", "זבין", "ושלישיתן", "טהורין", "ושלישיתן", "טמאי", "מתים", "אמר", "רבי", "מני", "בר", "פטיש", "אותן", "טמאי", "מתים", "אינן", "עושין", "לא", "את", "הראשון", "ולא", "השני"]
def paragraph3 : List String := ["בראשון", "לא", "עבדי", "הגדילו", "זבין", "על", "הטהורים", "דלא", "עבדי", "בטומאה", "הוה", "ליה", "טמאי", "מתים", "מיעוטא", "ומיעוטא", "לא", "עבדי", "בראשון", "בשני", "לא", "עבדי", "נצרפו", "זבין", "עם", "טמאי", "מתים", "דלא", "עבדי", "בראשון", "הוו", "להו", "רובא", "ורובא", "לא", "מדחו", "לפסח", "שני:"]

def words : List String := paragraph2 ++ paragraph3
abbrev isMajority (part whole : Nat) : Bool := whole < 2 * part

def inPassage (p : Person) : Bool :=
  if p = «rav-mani-b-patish» then decide ((words.drop 10).take 4 = ["רבי", "מני", "בר", "פטיש"]) else
  false

theorem textualCase  :
    (inPassage «rav-mani-b-patish» = true ∧
     (words.drop 14).take 8 = ["אותן", "טמאי", "מתים", "אינן", "עושין", "לא", "את", "הראשון"]) ∧
    (isMajority 1 (1 + 1 + 1) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mani-b-patish» = true ∧
     (words.drop 54).take 8 = ["הוו", "להו", "רובא", "ורובא", "לא", "מדחו", "לפסח", "שני:"]) ∧
    (isMajority (1 + 1) 3 = true ∧ isMajority 1 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdsOfACommunityAtPesach
