import VerifiedTalmud.Catalog
/-! 63b:12–13. The first flag marks an ornament, the second a part that performs an action. The clapper is wanted for its sound and performs an action, so it receives impurity. Rabba bar bar Ḥana reports from Rabbi Yoḥanan a family whose women took wide steps; they made leg bands joined by a chain to keep their steps short, so the chain performs an action. -/
namespace Talmud.GarterChainBetweenTheLegs
open Catalog

def paragraph12 : List String := ["בשלמא", "התם", "קא", "בעו", "לה", "לקלא", "וקעביד", "מעשה", "הכא", "מאי", "מעשה", "קעביד"]
def paragraph13 : List String := ["הכא", "נמי", "קא", "עביד", "מעשה", "דאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "משפחה", "אחת", "היתה", "בירושלים", "שהיו", "פסיעותיהן", "גסות", "והיו", "בתולותיהן", "נושרות", "עשו", "להן", "כבלים", "והטילו", "שלשלת", "ביניהן", "שלא", "יהיו", "פסיעותיהן", "גסות", "ולא", "היו", "בתולותיהן", "נושרות", "איתער", "בהו", "ר'", "ירמיה", "אמר", "להו", "יישר", "וכן", "א\"ר", "יוחנן"]

def words : List String := paragraph12 ++ paragraph13
abbrev receivesImpurity (ornament performsAction : Bool) : Bool := ornament || performsAction

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 17).take 5 = ["דאמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["קא", "בעו", "לה", "לקלא", "וקעביד", "מעשה"]) ∧
    (receivesImpurity false true = true ∧ receivesImpurity false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 6 = ["עשו", "להן", "כבלים", "והטילו", "שלשלת", "ביניהן"]) ∧
    (receivesImpurity o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.GarterChainBetweenTheLegs
