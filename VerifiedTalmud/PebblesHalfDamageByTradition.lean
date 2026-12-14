import VerifiedTalmud.Catalog
/-! 17b:12–13. Sumakhos treats force set in motion as the animal’s body, so the owner pays in full. The model gives full payment when the force counts as the body and half under the tradition about pebbles. The flags mark force treated as the body and damage by pebbles. The Rabbis also treat it as the body; half damage for pebbles is a received halakha. -/
namespace Talmud.PebblesHalfDamageByTradition
open Catalog

def paragraph12 : List String := ["אמר", "רבא", "בשלמא", "סומכוס", "קסבר", "כחו", "כגופו", "דמי", "אלא", "רבנן", "אי", "כגופו", "דמי", "כוליה", "נזק", "בעי", "לשלם", "ואי", "לאו", "כגופו", "דמי", "חצי", "נזק", "נמי", "לא", "לשלם"]
def paragraph13 : List String := ["הדר", "אמר", "רבא", "לעולם", "כגופו", "דמי", "וחצי", "נזק", "צרורות", "הלכתא", "גמירי", "לה"]

def words : List String := paragraph12 ++ paragraph13
abbrev payment (damage : Nat) (likeBody halfByTradition : Bool) : Nat := if halfByTradition then damage / 2 else if likeBody then damage else 0
abbrev halfTradition (likeBody pebbles : Bool) := likeBody && pebbles

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «sumkhos» then decide ((words.drop 3).take 1 = ["סומכוס"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 2).take 6 = ["בשלמא", "סומכוס", "קסבר", "כחו", "כגופו", "דמי"]) ∧
    (payment d true false = d ∧ payment 100 true true = 50) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 32).take 6 = ["וחצי", "נזק", "צרורות", "הלכתא", "גמירי", "לה"]) ∧
    (halfTradition true true = true ∧ halfTradition b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PebblesHalfDamageByTradition
