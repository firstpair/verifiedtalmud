import VerifiedTalmud.Catalog
/-! 55b:5–7. The first flag marks treading with a gentile, the second the later mishna. Rav Huna assigns one ruling to the first mishna and one to the later. The same flags. At first one could tread with a gentile; later the court forbade it because of Rav Huna’s concern. -/
namespace Talmud.TreadingWithAGentileFirstAndLastMishna
open Catalog

def paragraph5 : List String := ["ת\"ש", "ירד", "לבור", "מה", "שבבור", "אסור", "והשאר", "מותר", "אמר", "רב", "הונא", "לא", "קשיא", "כאן", "במשנה", "ראשונה", "כאן", "במשנה", "אחרונה"]
def paragraph6 : List String := ["דתניא", "בראשונה", "היו", "אומרים", "בד\"ד", "אין", "בוצרין", "עם", "העובד", "כוכבים", "בגת", "שאסור", "לגרום", "טומאה", "לחולין", "שבא\"י", "ואין", "דורכין", "עם", "ישראל", "שעושה", "פירותיו", "בטומאה", "שאסור", "לסייע", "ידי", "עוברי", "עבירה", "אבל", "דורכים", "עם", "העובד", "כוכבים", "בגת", "ולא", "חיישינן", "לדרב", "הונא"]
def paragraph7 : List String := ["וחזרו", "לומר", "דב\"ד", "אין", "דורכין", "עם", "העובד", "כוכבים", "בגת", "משום", "דרב", "הונא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayTread (withGentile laterMishna : Bool) := !withGentile || !laterMishna

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 13).take 6 = ["כאן", "במשנה", "ראשונה", "כאן", "במשנה", "אחרונה"]) ∧
    (mayTread true false = true ∧ mayTread false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 47).take 6 = ["אבל", "דורכים", "עם", "העובד", "כוכבים", "בגת"]) ∧
    (mayTread true false = true ∧ mayTread true true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TreadingWithAGentileFirstAndLastMishna
