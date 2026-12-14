import VerifiedTalmud.Catalog
/-! 20a:8. A true flag marks a Hebrew slave who has a wife and children. The Rabbi Eliezer ben Yaakov whose words are explained is not identified among his namesakes. Compare two slaves by family status alone. -/
namespace Talmud.AloneInAloneOut
open Catalog

def words : List String := ["ר'", "אליעזר", "בן", "יעקב", "אומר", "יחידי", "נכנס", "יחידי", "יצא", "מאי", "יחידי", "יצא", "אמר", "רב", "נחמן", "בר", "יצחק", "הכי", "קאמר", "יש", "לו", "אשה", "ובנים", "רבו", "מוסר", "לו", "שפחה", "כנענית", "אין", "לו", "אשה", "ובנים", "אין", "רבו", "מוסר", "לו", "שפחה", "כנענית"]

abbrev givesMaid (family : Bool) := family

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 19).take 9 = ["יש", "לו", "אשה", "ובנים", "רבו", "מוסר", "לו", "שפחה", "כנענית"]) ∧
    (givesMaid f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 28).take 10 = ["אין", "לו", "אשה", "ובנים", "אין", "רבו", "מוסר", "לו", "שפחה", "כנענית"] ∧
     (words.drop 5).take 4 = ["יחידי", "נכנס", "יחידי", "יצא"]) ∧
    (givesMaid a ≠ givesMaid b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AloneInAloneOut
