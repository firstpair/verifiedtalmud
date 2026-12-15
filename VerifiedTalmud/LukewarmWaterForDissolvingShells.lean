import VerifiedTalmud.Catalog
/-! 22b:5–6. The flags mark that the water is lukewarm and that the pieces dissolved. Reish Lakish: the test is done in lukewarm water; pieces that dissolve there are blood and she is impure. Rabban Shimon ben Gamliel, who in the baraita crushes them with saliva on the nail, is taken as the second of the name, the usual tanna of such baraitot; Ravina names the difference. h counts hours of soaking. The mishna on carcasses requires a full day (twenty-four hours); the Gemara asks whether blood needs the same and leaves it unresolved. -/
namespace Talmud.LukewarmWaterForDissolvingShells
open Catalog

def paragraph5 : List String := ["אמר", "ריש", "לקיש", "ובפושרין", "תניא", "נמי", "הכי", "תטיל", "למים", "ובפושרין", "רשב\"ג", "אומר", "ממעכתו", "ברוק", "על", "גבי", "הצפורן", "מאי", "בינייהו", "אמר", "רבינא", "מעוך", "על", "ידי", "הדחק", "איכא", "בינייהו"]
def paragraph6 : List String := ["התם", "תנן", "כמה", "היא", "שרייתן", "בפושרין", "מעת", "לעת", "הכא", "מאי", "מי", "בעינא", "מעת", "לעת", "או", "לא"]

def words : List String := paragraph5 ++ paragraph6
abbrev bloodTest (lukewarm dissolved : Bool) : Bool := lukewarm && dissolved
abbrev hoursShort (h : Nat) : Nat := 24 - h

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 10).take 1 = ["רשב\"ג"]) else
  if p = «ravina-(i)» then decide ((words.drop 20).take 1 = ["רבינא"]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 4 = ["אמר", "ריש", "לקיש", "ובפושרין"]) ∧
    (bloodTest l d = true ↔ l = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence (h : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 29).take 6 = ["כמה", "היא", "שרייתן", "בפושרין", "מעת", "לעת"]) ∧
    (h ≥ 24 → hoursShort h = 0) := by
  refine ⟨by decide, ?_⟩
  unfold hoursShort
  omega

end Talmud.LukewarmWaterForDissolvingShells
