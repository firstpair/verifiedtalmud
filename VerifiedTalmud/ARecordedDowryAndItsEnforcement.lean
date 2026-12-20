import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 104b:5. Compare a binding commitment at face value with recording a double amount for honor without a formal act. Under the half-collection custom both preserve the actual dowry. Apply the response to Ravina’s question to Mareimar. Where an act of acquisition binds the recorded enhancement, doing both would add one full actual amount and strictly increases collection for a positive dowry. -/
namespace Talmud.ARecordedDowryAndItsEnforcement
open Catalog

def words : List String := ["רבינא", "משבח", "וכתיב", "לברתיה", "אמרו", "ליה", "נקני", "מיניה", "דמר", "אמר", "להו", "אי", "מקנא", "לא", "מיכפל", "אי", "מיכפל", "לא", "מיקנא"]
def context104bp4 : List String := ["א\"ל", "רבינא", "למרימר", "והתניא", "לכפול", "גובה", "מחצה", "לא", "קשיא", "הא", "דקני", "מיניה", "הא", "דלא", "קני", "מיניה"]


def collectible (actual : Nat) (doubled acquired : Bool) :=
  if doubled && acquired then 2*actual else actual

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "משבח"]) else
  if p = «mareimar» then decide ((context104bp4.drop 2).take 1 = ["למרימר"]) else
  false

theorem alternatives (a : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 11).take 8 = ["אי", "מקנא", "לא", "מיכפל", "אי", "מיכפל", "לא", "מיקנא"]) ∧
    (collectible a false true = collectible a true false ∧ collectible a true false = a) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl⟩

theorem combination (a : Nat) :
    (inPassage «mareimar» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context104bp4.drop 9).take 7 = ["הא", "דקני", "מיניה", "הא", "דלא", "קני", "מיניה"] ∧
     (words.drop 6).take 3 = ["נקני", "מיניה", "דמר"] ∧
     (words.drop 11).take 4 = ["אי", "מקנא", "לא", "מיכפל"]) ∧
    (collectible a true true = collectible a true false + a ∧ (collectible a false true < collectible a true true ↔ 0 < a)) := by
  refine ⟨by decide, ?_⟩
  simp [collectible]
  omega

end Talmud.ARecordedDowryAndItsEnforcement
