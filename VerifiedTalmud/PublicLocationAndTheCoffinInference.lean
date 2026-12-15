import VerifiedTalmud.Catalog
/-! 151a:10. Ulla’s location evidence concerns the grave. The second coordinate tracks whether that evidence extends to a coffin. The coffin lies on that very grave. Within this argument the location and the association must both be established. -/
namespace Talmud.PublicLocationAndTheCoffinInference
open Catalog

def words : List String := ["עשו", "לו", "ארון", "וחפרו", "לו", "קבר", "וכו':", "אמאי", "הכא", "נמי", "ימתין", "בכדי", "שיעשו", "אמר", "עולא", "בעומד", "באסרטיא", "תינח", "קבר", "ארון", "מאי", "איכא", "למימר", "א\"ר", "אבהו", "במוטל", "על", "קברו:"]

abbrev evidence (street onGrave : Bool) := (street, street && onGrave)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 14).take 1 = ["עולא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 23).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 13).take 4 = ["אמר", "עולא", "בעומד", "באסרטיא"] ∧
     (words.drop 17).take 6 = ["תינח", "קבר", "ארון", "מאי", "איכא", "למימר"]) ∧
    (evidence s false = (s,false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s g : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 23).take 5 = ["א\"ר", "אבהו", "במוטל", "על", "קברו:"]) ∧
    (evidence s g = (true,true) ↔ s = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.PublicLocationAndTheCoffinInference
