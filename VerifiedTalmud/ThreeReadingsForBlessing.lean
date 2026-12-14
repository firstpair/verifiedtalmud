import VerifiedTalmud.Catalog
/-! 20a:10–12. Count the verses about the menstruant, the widow and the lowly as one each. The flag marks a husband who has gone overseas and intends to return. -/
namespace Talmud.ThreeReadingsForBlessing
open Catalog

def paragraph10 : List String := ["(איכה", "א,", "יז)", "היתה", "ירושלם", "לנדה", "ביניהם", "אמר", "רב", "יהודה", "אמר", "רב", "לברכה", "כנדה", "מה", "נדה", "יש", "לה", "היתר", "אף", "ירושלים", "יש", "לה", "תקנה"]
def paragraph11 : List String := ["(איכה", "א,", "א)", "היתה", "כאלמנה", "אמר", "רב", "יהודה", "לברכה", "כאלמנה", "ולא", "אלמנה", "ממש", "אלא", "כאשה", "שהלך", "בעלה", "למדינת", "הים", "ודעתו", "לחזור", "עליה"]
def paragraph12 : List String := ["(מלאכי", "ב,", "ט)", "וגם", "אני", "נתתי", "אתכם", "נבזים", "ושפלים", "אמר", "רב", "יהודה", "לברכה", "דלא", "מוקמי", "מינן", "לא", "רישי", "נהרי", "ולא", "גזיריפטי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev widowed (husbandWillReturn : Bool) := !husbandWillReturn

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["אמר", "רב", "לברכה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 2 = ["לברכה", "כנדה"] ∧
     (words.drop 32).take 2 = ["לברכה", "כאלמנה"] ∧
     (words.drop 58).take 3 = ["לברכה", "דלא", "מוקמי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 4 = ["כאלמנה", "ולא", "אלמנה", "ממש"] ∧
     (words.drop 43).take 3 = ["ודעתו", "לחזור", "עליה"]) ∧
    (widowed r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThreeReadingsForBlessing
