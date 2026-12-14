import VerifiedTalmud.Catalog
/-! 22b:15–16. The first flag marks a service the slave does for his new master, the second Rabbi Shimon’s view that lifting acquires in every case. Loosening the master’s shoe or carrying his clothes to the bathhouse acquires him. The slave lifting his master acquires; the master lifting the slave does not, except for Rabbi Shimon, for whom lifting acquires everywhere. Rabbi Shimon is not linked because several Tannaim bear the name. -/
namespace Talmud.SlaveAcquiredByServiceOrLifting
open Catalog

def paragraph15 : List String := ["תנו", "רבנן", "כיצד", "בחזקה", "התיר", "לו", "מנעלו", "או", "הוליך", "כליו", "אחריו", "לבית", "המרחץ", "הפשיטו", "הרחיצו", "סכו", "גרדו", "הלבישו", "הנעילו", "הגביהו", "קנאו", "אמר", "ר'", "שמעון", "לא", "תהא", "חזקה", "גדולה", "מהגבהה", "שהגבהה", "קונה", "בכל", "מקום", "מאי", "קאמר"]
def paragraph16 : List String := ["אמר", "רב", "אשי", "הגביהו", "הוא", "לרבו", "קנאו", "הגביהו", "רבו", "לו", "לא", "קנאו", "אמר", "רבי", "שמעון", "לא", "תהא", "חזקה", "גדולה", "מהגבהה", "שהגבהה", "קונה", "בכל", "מקום"]

def words : List String := paragraph15 ++ paragraph16
abbrev acquires (slaveServesMaster followsShimon : Bool) := slaveServesMaster || followsShimon

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 35).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 9 = ["התיר", "לו", "מנעלו", "או", "הוליך", "כליו", "אחריו", "לבית", "המרחץ"]) ∧
    (acquires true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 42).take 5 = ["הגביהו", "רבו", "לו", "לא", "קנאו"]) ∧
    (acquires false false = false ∧ acquires l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SlaveAcquiredByServiceOrLifting
