import VerifiedTalmud.Catalog
/-! 20a:16. The flags mark softness like a reed and stiffness like a cedar. Only soft and not stiff is the right temper. He grew arrogant because he had learned much Torah; arrogance is the cedar’s stiffness, and without softness the temper fails whatever else. -/
namespace Talmud.SoftAsAReedNotStiffAsACedar
open Catalog

def words : List String := ["תנו", "רבנן", "לעולם", "יהא", "אדם", "רך", "כקנה", "ואל", "יהא", "קשה", "כארז", "מעשה", "שבא", "רבי", "אלעזר", "(בן", "ר')", "שמעון", "ממגדל", "גדור", "מבית", "רבו", "והיה", "רכוב", "על", "החמור", "ומטייל", "על", "שפת", "נהר", "ושמח", "שמחה", "גדולה", "והיתה", "דעתו", "גסה", "עליו", "מפני", "שלמד", "תורה", "הרבה"]

abbrev rightTemper (softAsReed stiffAsCedar : Bool) : Bool := softAsReed && !stiffAsCedar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 13).take 5 = ["רבי", "אלעזר", "(בן", "ר')", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 2).take 5 = ["לעולם", "יהא", "אדם", "רך", "כקנה"]) ∧
    (rightTemper true false = true ∧ rightTemper s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 33).take 8 = ["והיתה", "דעתו", "גסה", "עליו", "מפני", "שלמד", "תורה", "הרבה"]) ∧
    (rightTemper false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SoftAsAReedNotStiffAsACedar
