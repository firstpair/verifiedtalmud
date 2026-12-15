import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73a:11. Rabbah is the narrator. The ordered pair identifies Hurmin as the son of Lilith. Model the narrative as positions along parallel paths. Equal additional progress is a conditional illustration, with no claim about measured speeds. -/
namespace Talmud.HurminAndTheRiderBelow
open Catalog

def words : List String := ["אמר", "רבה", "לדידי", "חזי", "לי", "הורמין", "בר", "לילית", "כי", "קא", "רהיט", "אקופיא", "דשורא", "דמחוזא", "ורהיט", "פרשא", "כי", "רכיב", "חיותא", "מתתאיה", "ולא", "יכיל", "ליה", "זמנא", "חדא", "הוה", "מסרגאן", "ליה", "תרתי", "כודנייתי", "וקיימן"]

abbrev kin := («hurmin-son-of-lilith»,«lilith»)
abbrev ahead (runner rider : Nat) := rider < runner

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «hurmin-son-of-lilith» then decide ((words.drop 5).take 1 = ["הורמין"]) else
  if p = «lilith» then decide ((words.drop 7).take 1 = ["לילית"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «hurmin-son-of-lilith» = true ∧
     inPassage «lilith» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבה", "לדידי", "חזי", "לי", "הורמין", "בר", "לילית"]) ∧
    (kin.1 ≠ kin.2 ∧ «rabbah-b-nachmani» ≠ kin.1 ∧ «rabbah-b-nachmani» ≠ kin.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h r d : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «hurmin-son-of-lilith» = true ∧
     inPassage «lilith» = true ∧
     (words.drop 8).take 6 = ["כי", "קא", "רהיט", "אקופיא", "דשורא", "דמחוזא"] ∧
     (words.drop 14).take 9 = ["ורהיט", "פרשא", "כי", "רכיב", "חיותא", "מתתאיה", "ולא", "יכיל", "ליה"]) ∧
    (ahead (h+d) (r+d) ↔ ahead h r) := by
  refine ⟨by decide, ?_⟩
  unfold ahead
  omega

end Talmud.HurminAndTheRiderBelow
