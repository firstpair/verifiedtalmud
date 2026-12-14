import VerifiedTalmud.Catalog
/-! 54b:7–8. The first flag marks doubt about the fixing of the month, the second doubt about twilight. As Rav Sheisha son of Rav Idi explained elsewhere, the doubt is about the month. The first flag marks pregnant or nursing women, the second the Ninth of Av. On the Ninth of Av they fast in full, as on Yom Kippur; on lesser public fasts they do not. -/
namespace Talmud.NinthOfAvTwilight
open Catalog

def paragraph7 : List String := ["מאי", "ספיקו", "מותר", "לאו", "בין", "השמשות", "לא", "כדאמר", "רב", "שישא", "בריה", "דרב", "אידי", "לקביעא", "דירחא", "הכא", "נמי", "לקביעא", "דירחא"]
def paragraph8 : List String := ["דרש", "רבא", "עוברות", "ומניקות", "מתענות", "ומשלימות", "בו", "כדרך", "שמתענות", "ומשלימות", "ביום", "הכיפורים", "ובין", "השמשות", "שלו", "אסור", "וכן", "אמרו", "משמיה", "דר'", "יוחנן", "ומי", "אמר", "ר'", "יוחנן", "הכי", "והאמר", "רבי", "יוחנן", "תשעה", "באב", "אינו", "כתענית", "ציבור", "מאי", "לאו", "לבין", "השמשות", "לא", "למלאכה"]

def words : List String := paragraph7 ++ paragraph8
abbrev doubtPermitted (aboutMonth aboutTwilight : Bool) := aboutMonth && !aboutTwilight
abbrev fastsFully (pregnantOrNursing nineAv : Bool) := nineAv || !pregnantOrNursing

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 8).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["דרש", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 3 = ["והאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["לקביעא", "דירחא", "הכא", "נמי", "לקביעא", "דירחא"]) ∧
    (doubtPermitted true false = true ∧ doubtPermitted m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 5 = ["עוברות", "ומניקות", "מתענות", "ומשלימות", "בו"]) ∧
    (fastsFully p true = true ∧ fastsFully true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NinthOfAvTwilight
