import VerifiedTalmud.Catalog
/-! 44b:17. The first flag says the mishna also lists the very dark priest, the second that the two blemishes are the same. Both cannot be listed if they are one. Rabbi Ḥanina ben Antigonos does not list the very dark priest, so on his list the blemish may stand alone. -/
namespace Talmud.DarkSkinAndRabbiHaninaBenAntigonos
open Catalog

def words : List String := ["היינו", "כושי", "רבי", "חנינא", "בן", "אנטיגנוס", "לא", "תני", "כושי:"]

abbrev listedSeparately (teachesCushi sameBlemish : Bool) : Bool := !(teachesCushi && sameBlemish)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 2).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 0).take 2 = ["היינו", "כושי"]) ∧
    (listedSeparately true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 2).take 7 = ["רבי", "חנינא", "בן", "אנטיגנוס", "לא", "תני", "כושי:"]) ∧
    (listedSeparately false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DarkSkinAndRabbiHaninaBenAntigonos
