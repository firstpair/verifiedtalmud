import VerifiedTalmud.Catalog
/-! 45b:1–2. The flags mark Beit Hillel’s view, produce rather than coins, and the second version. In the first version all agree for produce, since rotting produce is not held back. The flags are as before. In the second version Beit Shammai forbid even produce, so only Beit Hillel permit. -/
namespace Talmud.SilverForGoldDinarOfSecondTithe
open Catalog

def paragraph1 : List String := ["שמא", "ישהה", "עליותיו", "דזימנין", "דלא", "מלו", "זוזי", "בדינרא", "ולא", "מסיק", "ובית", "הלל", "סברי", "לא", "גזרינן", "שמא", "ישהה", "עליותיו", "דכי", "לא", "מלו", "נמי", "בדינרא", "אסוקי", "מסיק", "להו", "אבל", "בפירות", "על", "דינרין", "דברי", "הכל", "מחללינן", "דכיון", "דמרקבי", "לא", "משהי", "להו"]
def paragraph2 : List String := ["וחד", "אמר", "אפילו", "בפירות", "על", "דינרין", "נמי", "מחלוקת"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (hillel produce secondVersion : Bool) : Bool := hillel || (produce && !secondVersion)

theorem textualCase (h : Bool) :
    ((words.drop 26).take 7 = ["אבל", "בפירות", "על", "דינרין", "דברי", "הכל", "מחללינן"]) ∧
    (permitted h true false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 40).take 6 = ["אפילו", "בפירות", "על", "דינרין", "נמי", "מחלוקת"]) ∧
    (permitted h true true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SilverForGoldDinarOfSecondTithe
