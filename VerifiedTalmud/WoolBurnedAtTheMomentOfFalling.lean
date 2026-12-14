import VerifiedTalmud.Catalog
/-! 99a:2–3. The wool burned as it fell into the cauldron, before any enhancement; with no enhancement nothing more is owed, whoever owns enhancement (second flag). Wool and herbs both belonged to the owner and the dyer took only his wage; the second flag marks the owner’s herbs. The Gemara then calls this a mere deflection. Rav Asi, whose view is discussed, is left unnamed because the catalog has two entries labelled רב אסי. -/
namespace Talmud.WoolBurnedAtTheMomentOfFalling
open Catalog

def paragraph2 : List String := ["אמר", "שמואל", "הכא", "במאי", "עסקינן", "כגון", "שהקדיחו", "בשעת", "נפילה", "דליכא", "שבחא", "אבל", "הקדיחו", "לאחר", "נפילה", "מאי", "נותן", "לו", "דמי", "צמרו", "ושבחו", "לימא", "שמואל", "לית", "ליה", "דרב", "אסי"]
def paragraph3 : List String := ["אמר", "לך", "שמואל", "הכא", "במאי", "עסקינן", "כגון", "דצמר", "וסמנין", "דבעל", "הבית", "וצבע", "אגר", "ידיה", "הוא", "דשקיל"]

def words : List String := paragraph2 ++ paragraph3
abbrev owesEnhancement (burnedAfterFalling craftsmanAcquires : Bool) := burnedAfterFalling && !craftsmanAcquires
abbrev onlyWages (ownerWool ownerHerbs : Bool) := ownerWool && ownerHerbs

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אמר", "שמואל", "הכא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 6 = ["כגון", "שהקדיחו", "בשעת", "נפילה", "דליכא", "שבחא"]) ∧
    (owesEnhancement false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 4 = ["דצמר", "וסמנין", "דבעל", "הבית"]) ∧
    (onlyWages true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WoolBurnedAtTheMomentOfFalling
