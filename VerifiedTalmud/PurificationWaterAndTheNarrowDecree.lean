import VerifiedTalmud.Catalog
/-! 16b:3–4. Model the water rationale as applying to corpse impurity. Compare a decree limited to that case with one covering all impurities. Test scope without choosing a final explanation for the broader view. -/
namespace Talmud.PurificationWaterAndTheNarrowDecree
open Catalog

def paragraph3 : List String := ["מ\"ט", "משום", "גדר", "מי", "חטאת", "נגעו", "בה"]
def paragraph4 : List String := ["הניחא", "למאן", "דאמר", "לא", "לכל", "הטומאות", "אמרו", "אלא", "לטומאת", "המת", "בלבד", "אמרו", "שפיר"]

def words : List String := paragraph3 ++ paragraph4
abbrev covered (broad corpse : Bool) := broad || corpse
abbrev explained (corpse : Bool) := corpse

theorem textualCase (b : Bool) :
    ((words.drop 1).take 6 = ["משום", "גדר", "מי", "חטאת", "נגעו", "בה"] ∧
     (words.drop 14).take 6 = ["אלא", "לטומאת", "המת", "בלבד", "אמרו", "שפיר"]) ∧
    ((∀ c : Bool, covered b c = true → explained c = true) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    ((words.drop 10).take 8 = ["לא", "לכל", "הטומאות", "אמרו", "אלא", "לטומאת", "המת", "בלבד"]) ∧
    (covered true c ≠ covered false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PurificationWaterAndTheNarrowDecree
