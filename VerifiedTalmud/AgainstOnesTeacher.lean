import VerifiedTalmud.Catalog
/-! 110a:9–10. Number the acts 0 for disputing, 1 for quarrelling, 2 for complaining and 3 for suspecting. Each sage is given the act his saying names. The numbering is the same as in the first statement. -/
namespace Talmud.AgainstOnesTeacher
open Catalog

def paragraph9 : List String := ["אמר", "רב", "חסדא", "כל", "החולק", "על", "רבו", "כחולק", "על", "השכינה", "שנאמר", "(במדבר", "כו,", "ט)", "בהצותם", "על", "ה'", "א\"ר", "חמא", "ברבי", "חנינא", "כל", "העושה", "מריבה", "עם", "רבו", "כעושה", "עם", "שכינה", "שנאמר", "(במדבר", "כ,", "יג)", "המה", "מי", "מריבה", "אשר", "רבו", "בני", "ישראל", "(על)", "[את]", "ה'"]
def paragraph10 : List String := ["א\"ר", "חנינא", "בר", "פפא", "כל", "המתרעם", "על", "רבו", "כאילו", "מתרעם", "על", "השכינה", "שנאמר", "(שמות", "טז,", "ח)", "לא", "עלינו", "תלונותיכם", "כי", "(אם)", "על", "ה'", "א\"ר", "אבהו", "כל", "המהרהר", "אחר", "רבו", "כאילו", "מהרהר", "אחר", "שכינה", "שנאמר", "(במדבר", "כא,", "ה)", "וידבר", "העם", "באלהים", "ובמשה"]

def words : List String := paragraph9 ++ paragraph10
abbrev saying (p : Person) : Option Nat := if p = «rav-chisda» then some 0 else if p = «rabbi-hama-b-r-hanina» then some 1 else if p = «rabbi-hanina-b-pappa» then some 2 else if p = «rabbi-abahu» then some 3 else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 18).take 3 = ["חמא", "ברבי", "חנינא"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 44).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 67).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 3).take 7 = ["כל", "החולק", "על", "רבו", "כחולק", "על", "השכינה"]) ∧
    (saying «rav-chisda» = some 0 ∧ saying «rabbi-hama-b-r-hanina» = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 68).take 8 = ["כל", "המהרהר", "אחר", "רבו", "כאילו", "מהרהר", "אחר", "שכינה"]) ∧
    (saying «rabbi-hanina-b-pappa» = some 2 ∧ saying «rabbi-abahu» = some 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgainstOnesTeacher
