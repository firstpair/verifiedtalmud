import VerifiedTalmud.Catalog
/-! 72b:17–18. The flag marks the time close to her expected period, the time the statement names. A true flag denotes his yevama and a false flag his wife. -/
namespace Talmud.GladdenBeforeCycle
open Catalog

def paragraph17 : List String := ["והאמר", "רבא", "חייב", "אדם", "לשמח", "אשתו", "בדבר", "מצוה", "סמוך", "לווסתה"]
def paragraph18 : List String := ["אי", "הכי", "אפי'", "יבמתו", "נמי", "יבמתו", "בזיז", "מינה", "אשתו", "לא", "בזיז", "מינה"]

def words : List String := paragraph17 ++ paragraph18
abbrev ravaDuty (nearCycle : Bool) := nearCycle
abbrev ashamed (yevamah : Bool) := yevamah

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["חייב", "אדם", "לשמח", "אשתו", "בדבר", "מצוה", "סמוך", "לווסתה"]) ∧
    (ravaDuty n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (y : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["יבמתו", "בזיז", "מינה", "אשתו", "לא", "בזיז", "מינה"]) ∧
    (ashamed y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.GladdenBeforeCycle
