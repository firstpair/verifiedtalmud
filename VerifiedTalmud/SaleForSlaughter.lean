import VerifiedTalmud.Catalog
/-! 20b:17–18. The flag marks property standing in the buyer’s own domain. A true flag marks an animal already slaughtered. Rabbi Yehuda allows a sale on condition of slaughter. -/
namespace Talmud.SaleForSlaughter
open Catalog

def paragraph17 : List String := ["התם", "טעמא", "מאי", "שרי", "ר'", "יהודה", "דלאו", "ברשותיה", "קיימי", "ולא", "מצי", "משהי", "להו", "אבל", "בהמה", "כיון", "דברשותיה", "דעובד", "כוכבים", "קיימא", "משהי", "לה", "או", "דלמא", "לא", "שנא"]
def paragraph18 : List String := ["ת\"ש", "דתניא", "בהמה", "ע\"מ", "לשחוט", "ושוחט", "דברי", "רבי", "יהודה", "רבי", "מאיר", "אומר", "אין", "מוכרין", "לו", "אלא", "שחוטה:"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayDelay (inHisDomain : Bool) := inHisDomain
abbrev yehudaSells (_slaughtered : Bool) := true
abbrev meirSells (slaughtered : Bool) := slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 36).take 1 = ["מאיר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["דלאו", "ברשותיה", "קיימי", "ולא", "מצי", "משהי", "להו"]) ∧
    (mayDelay d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 8 = ["רבי", "מאיר", "אומר", "אין", "מוכרין", "לו", "אלא", "שחוטה:"]) ∧
    (yehudaSells s ≠ meirSells s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SaleForSlaughter
