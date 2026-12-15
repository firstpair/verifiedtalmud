import VerifiedTalmud.Catalog
/-! 30a:8. Do not cut the myrtles from gentiles’ land yourselves; let the gentiles cut them and give them to you. The first flag marks a Jew cutting, the second land that was stolen. Typical gentiles are land robbers, so a myrtle a Jew cuts himself from stolen land is a stolen object. -/
namespace Talmud.LetTheGentilesCutTheMyrtle
open Catalog

def words : List String := ["אמר", "להו", "רב", "הונא", "להנהו", "אוונכרי", "כי", "זבניתו", "אסא", "מעכו\"ם", "לא", "תגזזו", "אתון", "אלא", "לגזזוה", "אינהו", "ויהבו", "לכו", "מאי", "טעמא", "סתם", "עובדי", "כוכבים", "גזלני", "ארעתא", "נינהו"]

abbrev fitForMitzva (cutByJew landStolen : Bool) : Bool := !(cutByJew && landStolen)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 10).take 8 = ["לא", "תגזזו", "אתון", "אלא", "לגזזוה", "אינהו", "ויהבו", "לכו"]) ∧
    (fitForMitzva false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 20).take 6 = ["סתם", "עובדי", "כוכבים", "גזלני", "ארעתא", "נינהו"]) ∧
    (fitForMitzva true true = false ∧ fitForMitzva true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LetTheGentilesCutTheMyrtle
