import VerifiedTalmud.Catalog
/-! 31a:7–8. The flags mark a running animal and that it faces the open field. Running toward the field it is lost property; toward the town it is not. The flags mark grazing among vineyards and that the vineyard is at risk. One clause speaks of loss of the land, which must be prevented; the other of loss of the animal itself, which grazing does not threaten. -/
namespace Talmud.RunningTowardTheFieldOrTheTown
open Catalog

def paragraph7 : List String := ["אלא", "אמר", "רבא", "רצה", "ארצה", "לא", "קשיא", "הא", "דאפה", "לגבי", "דברא", "הא", "דאפה", "לגבי", "מתא"]
def paragraph8 : List String := ["רועה", "ארועה", "נמי", "לא", "קשיא", "כאן", "באבידת", "גופה", "כאן", "באבידת", "קרקע"]

def words : List String := paragraph7 ++ paragraph8
abbrev isLost (running facingField : Bool) : Bool := running && facingField
abbrev lostFor (grazingInVineyard landAtRisk : Bool) : Bool := grazingInVineyard && landAtRisk

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 8 = ["הא", "דאפה", "לגבי", "דברא", "הא", "דאפה", "לגבי", "מתא"]) ∧
    (isLost true true = true ∧ isLost true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 20).take 6 = ["כאן", "באבידת", "גופה", "כאן", "באבידת", "קרקע"]) ∧
    (lostFor true true = true ∧ lostFor true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RunningTowardTheFieldOrTheTown
