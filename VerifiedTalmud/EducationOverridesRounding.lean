import VerifiedTalmud.Catalog
/-! 29a:7–9. Levels: 0 rabbinic, 1 Torah law. For Rabbi Yoḥanan the boy’s naziriteship is a halakha given to Moses, a Torah-level duty, so it overrides even a Torah-level ban on rounding. For Reish Lakish, quoted by Rabbi Yosei bar Ḥanina, rounding the whole head is banned only by the Sages, and the rabbinic duty of education overrides a rabbinic ban but would not override a Torah ban. -/
namespace Talmud.EducationOverridesRounding
open Catalog

def paragraph7 : List String := ["בשלמא", "לרבי", "יוחנן", "דאמר", "הלכה", "היא", "בנזיר", "משום", "הכי", "מגלח", "ועביד", "הקפה"]
def paragraph8 : List String := ["אלא", "לר'", "יוסי", "בר'", "חנינא", "אמר", "ר\"ל", "כדי", "לחנכו", "במצות", "הא", "קעביד", "הקפה"]
def paragraph9 : List String := ["קסבר", "הקפת", "כל", "הראש", "מדרבנן", "וחינוך", "מדרבנן", "ואתי", "חינוך", "דרבנן", "ודחי", "הקפה", "דרבנן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev overrides (dutyLevel prohibitionLevel : Nat) : Bool := prohibitionLevel ≤ dutyLevel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 13).take 4 = ["לר'", "יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 7 = ["בשלמא", "לרבי", "יוחנן", "דאמר", "הלכה", "היא", "בנזיר"]) ∧
    (overrides 1 1 = true ∧ overrides 1 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 6 = ["ואתי", "חינוך", "דרבנן", "ודחי", "הקפה", "דרבנן"]) ∧
    (overrides 0 0 = true ∧ overrides 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EducationOverridesRounding
