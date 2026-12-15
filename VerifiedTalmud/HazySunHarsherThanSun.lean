import VerifiedTalmud.Catalog
/-! 28b:15–16. The first flag marks sunlight, the second water heated by the sun. Rava taught that she may knead neither in the sun nor with sun-heated water; on a cloudy day the diffuse sunlight counts as sun. The first flag marks hazy sunlight through clouds, the second direct sunlight. Rav Naḥman says the hazy sun is harsher than the sun itself. -/
namespace Talmud.HazySunHarsherThanSun
open Catalog

def paragraph15 : List String := ["למאי", "נפקא", "מינה", "לשטוחי", "עורות", "אי", "נמי", "לכדדרש", "רבא", "אשה", "לא", "תלוש", "לא", "בחמה", "ולא", "בחמי", "חמה"]
def paragraph16 : List String := ["אמר", "רב", "נחמן", "זוהמא", "דשימשא", "קשי", "משימשא", "וסימניך", "דנא", "דחלא", "שברירי", "דשימשא", "קשו", "משימשא", "וסימניך", "דילפא"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayKnead (sunLight sunHeatedWater : Bool) : Bool := !sunLight && !sunHeatedWater
abbrev moreDamaging (hazy direct : Bool) : Bool := hazy && !direct

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (w l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 10 = ["לכדדרש", "רבא", "אשה", "לא", "תלוש", "לא", "בחמה", "ולא", "בחמי", "חמה"]) ∧
    (mayKnead true w = false ∧ mayKnead l true = false ∧ mayKnead false false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 20).take 4 = ["זוהמא", "דשימשא", "קשי", "משימשא"]) ∧
    (moreDamaging true false = true ∧ moreDamaging false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HazySunHarsherThanSun
