import VerifiedTalmud.Catalog
/-! 35b:21–22. For Levi (taken as Levi ben Sisi), who holds two sources of blood, the dispute is clear; for Rav, who holds one source, the Gemara asks what they dispute. The flags mark completed days, immersion and following Beit Hillel. Beit Shammai make the Torah depend on the days alone; Beit Hillel on the days and immersion. -/
namespace Talmud.DaysAndImmersionAfterBirth
open Catalog

def paragraph21 : List String := ["בשלמא", "ללוי", "היינו", "דאיכא", "בין", "ב\"ש", "וב\"ה", "אלא", "לרב", "מאי", "בינייהו"]
def paragraph22 : List String := ["איכא", "בינייהו", "יומי", "וטבילה", "דבית", "שמאי", "סברי", "ביומי", "תלה", "רחמנא", "וב\"ה", "סברי", "ביומי", "וטבילה"]

def words : List String := paragraph21 ++ paragraph22
abbrev pure (daysComplete immersed hillel : Bool) : Bool := daysComplete && (immersed || !hillel)

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 1).take 1 = ["ללוי"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["לרב"]) else
  false

theorem textualCase (i h : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["אלא", "לרב", "מאי", "בינייהו"]) ∧
    (pure true false false = true ∧ pure true false true = false ∧ pure false i h = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 6 = ["דבית", "שמאי", "סברי", "ביומי", "תלה", "רחמנא"]) ∧
    (pure true true h = true ∧ pure true false false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DaysAndImmersionAfterBirth
