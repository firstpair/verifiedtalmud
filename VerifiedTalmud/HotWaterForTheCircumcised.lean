import VerifiedTalmud.Catalog
/-! 134b:17. The halakha follows Rabbi Elazar ben Azarya: the baby may be washed until the third day, whether the water was heated on Shabbat or before, and whether the whole body or only the site. The first flag marks water heated on Shabbat, the second washing the whole body. Ravin reported that Rabbi Abbahu said in the name of Rabbi Elazar, and some say Rabbi Yoḥanan; the reason is that there is danger to the baby. Rabbi Elazar here is the Amora ben Pedat. -/
namespace Talmud.HotWaterForTheCircumcised
open Catalog

def words : List String := ["איתמר", "נמי", "כי", "אתא", "רבין", "א\"ר", "אבהו", "א\"ר", "אלעזר", "ואמרי", "לה", "א\"ר", "אבהו", "א\"ר", "יוחנן", "הלכה", "כר\"א", "בן", "עזריה", "בין", "בחמין", "שהוחמו", "בשבת", "בין", "בחמין", "שהוחמו", "מע\"ש", "בין", "הרחצת", "כל", "גופו", "בין", "הרחצת", "מילה", "מפני", "שסכנה", "היא", "לו:"]

abbrev mayWash (day : Nat) (heatedOnShabbat wholeBody : Bool) : Bool := decide (day ≤ 3)
abbrev citedBy (p : Person) : Option Person := if p = «ravin» then some «rabbi-abahu» else if p = «rabbi-abahu» then some «rabbi-elazar-b-pedat» else none

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 1 = ["אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 2 = ["אלעזר", "ואמרי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["יוחנן", "הלכה"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 17).take 2 = ["בן", "עזריה"]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 19).take 4 = ["בין", "בחמין", "שהוחמו", "בשבת"]) ∧
    (mayWash 3 h w = true ∧ mayWash 4 h w = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 34).take 3 = ["מפני", "שסכנה", "היא"]) ∧
    (citedBy «ravin» = some «rabbi-abahu» ∧ citedBy «rabbi-abahu» = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HotWaterForTheCircumcised
