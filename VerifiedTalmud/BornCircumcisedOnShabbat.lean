import VerifiedTalmud.Catalog
/-! 135a:9. The flag marks a child born circumcised. Both schools require drawing covenantal blood from him. The text reads Rabbi Eliezer HaKappar; he is identified with the catalog’s Rabbi Elazar HaKappar, the usual form of his name. The second flag marks Beit Shammai. The flag marks Beit Shammai, who permit desecrating Shabbat for it; Beit Hillel do not. Rav Yosef infers that the first Tanna permits it. -/
namespace Talmud.BornCircumcisedOnShabbat
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דתניא", "רבי", "אליעזר", "הקפר", "אומר", "לא", "נחלקו", "ב\"ש", "וב\"ה", "על", "נולד", "כשהוא", "מהול", "שצריך", "להטיף", "ממנו", "דם", "ברית", "על", "מה", "נחלקו", "לחלל", "עליו", "את", "השבת", "ב\"ש", "אומרים", "מחללין", "עליו", "את", "השבת", "וב\"ה", "אומרים", "אין", "מחללין", "עליו", "את", "השבת", "לאו", "מכלל", "דת\"ק", "סבר", "מחללין", "עליו", "את", "השבת"]

abbrev dripBlood (bornCircumcised shammai : Bool) : Bool := bornCircumcised
abbrev overridesShabbat (shammai : Bool) : Bool := shammai

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-elazar-hakappar» then decide ((words.drop 7).take 3 = ["רבי", "אליעזר", "הקפר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 11).take 2 = ["לא", "נחלקו"]) ∧
    (dripBlood true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 24).take 7 = ["על", "מה", "נחלקו", "לחלל", "עליו", "את", "השבת"]) ∧
    (overridesShabbat true = true ∧ overridesShabbat false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BornCircumcisedOnShabbat
