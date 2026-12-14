import VerifiedTalmud.Catalog
/-! 100a:1–2. Rava asks whether to go by the nut, which rests, or by the vessel, which does not; the dilemma stands unresolved (teiku), shown as no ruling. Liquid 1 is the oil and 2 the wine. The Rabbis say only the oil is disqualified; Rabbi Yoḥanan ben Nuri holds the two connected, so both are. -/
namespace Talmud.NutInAVesselAfloatOnWater
open Catalog

def paragraph1 : List String := ["לאו", "היינו", "הנחתן", "בעי", "רבא", "אגוז", "בכלי", "וכלי", "צף", "על", "גבי", "מים", "מהו", "מי", "אמרינן", "בתר", "אגוז", "אזלינן", "והא", "נייח", "או", "דילמא", "בתר", "כלי", "אזלינן", "והא", "לא", "נייח", "תיקו"]
def paragraph2 : List String := ["שמן", "על", "גבי", "יין", "מחלוקת", "ר'", "יוחנן", "בן", "נורי", "ורבנן", "דתנן", "שמן", "שצף", "על", "גבי", "יין", "ונגע", "טבול", "יום", "בשמן", "לא", "פסל", "אלא", "שמן", "ר'", "יוחנן", "בן", "נורי", "אומר", "שניהם", "חיבור", "זה", "לזה"]

def words : List String := paragraph1 ++ paragraph2
abbrev ruling : Option Bool := none
abbrev disqualified (connected : Bool) : Nat := if connected then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["בעי", "רבא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 34).take 4 = ["ר'", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 3).take 10 = ["בעי", "רבא", "אגוז", "בכלי", "וכלי", "צף", "על", "גבי", "מים", "מהו"]) ∧
    (ruling = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 49).take 4 = ["לא", "פסל", "אלא", "שמן"]) ∧
    (disqualified false = 1 ∧ disqualified true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NutInAVesselAfloatOnWater
