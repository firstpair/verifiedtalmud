import VerifiedTalmud.Catalog
/-! 22a:25. Rav Naḥman’s jug is broken: his leniency serves only sick people with an emission, and they are few. The first flag says it applies only to the sick, the second that they are rare. There was an incident in Usha, so the matter is not idle. The first flag says there was a precedent, the second that the rule applies only to the sick. -/
namespace Talmud.RavNahmansBrokenJug
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "אתבר", "חצביה", "דרב", "נחמן", "כי", "אתא", "רבין", "אמר", "באושא", "הוה", "עובדא"]

abbrev jugBroken (onlyForSick sickRare : Bool) : Bool := onlyForSick && sickRare
abbrev stillUseful (ushaIncident onlyForSick : Bool) : Bool := ushaIncident || !onlyForSick

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 3 = ["חצביה", "דרב", "נחמן"]) else
  if p = «ravin» then decide ((words.drop 7).take 3 = ["כי", "אתא", "רבין"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 3).take 4 = ["אתבר", "חצביה", "דרב", "נחמן"]) ∧
    (jugBroken true true = true ∧ jugBroken o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 7).take 7 = ["כי", "אתא", "רבין", "אמר", "באושא", "הוה", "עובדא"]) ∧
    (stillUseful true o = true ∧ stillUseful false true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavNahmansBrokenJug
