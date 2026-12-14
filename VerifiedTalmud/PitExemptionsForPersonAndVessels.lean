import VerifiedTalmud.Catalog
/-! 28b:2–3. The flags say the victim is a person, that he was killed, and that the damage is to vessels. Shmuel reads the verse as exempting the pit-digger for vessels and for a person, whatever else holds. The Gemara limits the exemption for a person to a case where he was killed; for injury the owner is liable for a person but still exempt for vessels. -/
namespace Talmud.PitExemptionsForPersonAndVessels
open Catalog

def paragraph2 : List String := ["כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי", "מכדי", "אבנו", "וסכינו", "ומשאו", "מבורו", "למדנו", "וכולן", "אני", "קורא", "בהן", "שור", "ולא", "אדם", "חמור", "ולא", "כלים"]
def paragraph3 : List String := ["והני", "מילי", "לענין", "קטלא", "אבל", "לענין", "נזקין", "אדם", "חייב", "וכלים", "פטורין"]

def words : List String := paragraph2 ++ paragraph3
abbrev pitLiable (person killed vessel : Bool) : Bool := if vessel then false else if person then !killed else true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["דשמואל"]) else
  false

theorem textualCase (p k : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 6 = ["שור", "ולא", "אדם", "חמור", "ולא", "כלים"]) ∧
    (pitLiable true true false = false ∧ pitLiable p k true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 7 = ["אבל", "לענין", "נזקין", "אדם", "חייב", "וכלים", "פטורין"]) ∧
    (pitLiable true false false = true ∧ pitLiable true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitExemptionsForPersonAndVessels
