import VerifiedTalmud.Catalog
/-! 95a:17–18. The flag marks a loss he caused with his own hands. There he lost his claim by his own act; blight is not his act, so the cases are not comparable and the dilemma stands. Rav Yeimar then speaks to Rav Ashi. The first flag marks his own act in the cited case, the second his own act in the case of blight. Blight is not his act, so the cases differ. -/
namespace Talmud.LostByHisOwnHands
open Catalog

def paragraph17 : List String := ["התם", "איהו", "דאפסיד", "נפשיה", "בידים"]
def paragraph18 : List String := ["א\"ל", "רב", "יימר", "לרב", "אשי"]

def words : List String := paragraph17 ++ paragraph18
abbrev comparable (ownActThere ownActHere : Bool) : Bool := ownActThere == ownActHere

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((words.drop 6).take 2 = ["רב", "יימר"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["התם", "איהו", "דאפסיד", "נפשיה", "בידים"]) ∧
    (comparable true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 2 = ["דאפסיד", "נפשיה"]) ∧
    (comparable true false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LostByHisOwnHands
