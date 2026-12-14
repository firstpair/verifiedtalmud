import VerifiedTalmud.Catalog
/-! 17b:5–6. Rabbi Yehoshua agrees here because the claim rests on the speaker’s own admission. The flag records that witnesses attest the field was the other person’s. -/
namespace Talmud.FieldWasYours
open Catalog

def paragraph5 : List String := ["ומודה", "רבי", "יהושע", "באומר", "לחבירו", "כו':", "וליתני", "מודה", "ר'", "יהושע", "באומר", "לחבירו", "שדה", "זו", "שלך", "היתה", "ולקחתיה", "ממך"]
def paragraph6 : List String := ["משום", "דקא", "בעי", "למיתני", "סיפא", "אם", "יש", "עדים", "שהיא", "שלו", "והוא", "אומר", "לקחתיה", "ממנו", "אינו", "נאמן", "היכי", "דמי"]

def words : List String := paragraph5 ++ paragraph6
abbrev believed (witnesses : Bool) := !witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 1 = ["יהושע"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 6 = ["שדה", "זו", "שלך", "היתה", "ולקחתיה", "ממך"]) ∧
    (believed false = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 23).take 11 = ["אם", "יש", "עדים", "שהיא", "שלו", "והוא", "אומר", "לקחתיה", "ממנו", "אינו", "נאמן"]) ∧
    (believed w = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FieldWasYours
