import VerifiedTalmud.Catalog
/-! 28a:28–29. The first flag marks the question of exemption from tithes (otherwise the owner’s monetary claim), the second the side the owner designated. Rava says both sides count as pe’a only to exempt them from tithes; in monetary law the owner may stop the poor from taking the side he did not designate. The baraita: one who renounces his vineyard and harvests it early in the morning owes the four gifts of fallen grapes, small clusters, forgotten sheaves and pe’a, but is exempt from tithes, because ownerless produce is exempt. -/
namespace Talmud.PeaFromBothSidesForTithes
open Catalog

def paragraph28 : List String := ["אמר", "רבא", "מאי", "זה", "וזה", "פאה", "לפוטרן", "מן", "המעשר"]
def paragraph29 : List String := ["כדתניא", "המפקיר", "את", "כרמו", "והשכים", "בבקר", "ובצרו", "חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפאה", "ופטור", "מן", "המעשר:"]

def words : List String := paragraph28 ++ paragraph29
abbrev countsAsPea (forTithes designatedSide : Bool) := designatedSide || forTithes
abbrev giftsOfOwnerless : List String := ["peret", "olelot", "shikhecha", "pea"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["מאי", "זה", "וזה", "פאה", "לפוטרן", "מן", "המעשר"]) ∧
    (countsAsPea true false = true ∧ countsAsPea false false = false ∧ countsAsPea f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפאה", "ופטור", "מן", "המעשר:"]) ∧
    (giftsOfOwnerless.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeaFromBothSidesForTithes
