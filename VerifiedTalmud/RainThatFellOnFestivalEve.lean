import VerifiedTalmud.Catalog
/-! 45b:7–9. Rav Yosef cites the baraita: rain that fell before the Festival has two thousand cubits in every direction, while rain that falls on the Festival is like the feet of every person, modelled as the limit of whoever takes it. If Rabbi Yoḥanan ben Nuri holds that ownerless objects acquire residence, the baraita is his; if not, it matches neither him nor the Rabbis, modelled as no author. -/
namespace Talmud.RainThatFellOnFestivalEve
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יוסף", "ת\"ש", "גשמים", "שירדו", "מעי\"ט", "יש", "להן", "אלפים", "אמה", "לכל", "רוח", "בי\"ט", "הרי", "הן", "כרגלי", "כל", "אדם"]
def paragraph8 : List String := ["אי", "אמרת", "בשלמא", "קסבר", "רבי", "יוחנן", "בן", "נורי", "חפצי", "הפקר", "קונין", "שביתה", "הא", "מני", "ר'", "יוחנן", "היא"]
def paragraph9 : List String := ["אלא", "אי", "אמרת", "חפצי", "הפקר", "אין", "קונין", "שביתה", "הא", "מני", "לא", "רבי", "יוחנן", "ולא", "רבנן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev waterLimit (fellOnEve : Bool) (ownerLimit : Nat) : Nat := if fellOnEve then 2000 else ownerLimit
abbrev baraitaAuthor (ownerlessAcquire : Bool) : Option Person := if ownerlessAcquire then some «rabbi-yohanan-b-nuri» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 23).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 7).take 6 = ["יש", "להן", "אלפים", "אמה", "לכל", "רוח"]) ∧
    (waterLimit true n = 2000 ∧ waterLimit false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [waterLimit]

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 46).take 5 = ["לא", "רבי", "יוחנן", "ולא", "רבנן"]) ∧
    (baraitaAuthor true = some «rabbi-yohanan-b-nuri» ∧ baraitaAuthor false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainThatFellOnFestivalEve
