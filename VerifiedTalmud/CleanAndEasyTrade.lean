import VerifiedTalmud.Catalog
/-! 82a:11–13. Role 0 is king, 1 High Priest, 2 any other office. From those whose trade is with women one appoints neither king nor High Priest, not because they are unfit but because their trade is lowly. Bar Kappara: always teach your son a clean and easy trade; Rav Yehuda then names one. The first flag marks a clean trade, the second an easy one. -/
namespace Talmud.CleanAndEasyTrade
open Catalog

def paragraph11 : List String := ["גמ׳", "תנו", "רבנן", "כל", "שעסקיו", "עם", "הנשים", "סורו", "רע", "כגון", "הצורפים", "והסריקים", "והנקורות", "והרוכלין", "והגרדיים", "והספרים", "והכובסים", "והגרע", "והבלן", "והבורסקי", "אין", "מעמידים", "מהם", "לא", "מלך", "ולא", "כהן", "גדול", "מאי", "טעמא", "לא", "משום", "דפסילי", "אלא", "משום", "דזיל", "אומנותיהו"]
def paragraph12 : List String := ["תנו", "רבנן", "עשרה", "דברים", "נאמרו", "בגרע", "מהלך", "על", "צידו", "ורוחו", "גסה", "ונתלה", "ויושב", "ועינו", "צרה", "ועינו", "רעה", "אוכל", "הרבה", "ומוציא", "קימעא", "וחשוד", "על", "העריות", "ועל", "הגזל", "ועל", "שפיכות", "דמים"]
def paragraph13 : List String := ["דרש", "בר", "קפרא", "לעולם", "ילמד", "אדם", "את", "בנו", "אומנות", "נקיה", "וקלה", "מאי", "היא", "אמר", "רב", "יהודה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev appointable (role : Nat) (womenTrade : Bool) : Bool := !womenTrade || decide (role ≥ 2)
abbrev goodTrade (clean easy : Bool) : Bool := clean && easy

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 66).take 3 = ["דרש", "בר", "קפרא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 79).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 8 = ["אין", "מעמידים", "מהם", "לא", "מלך", "ולא", "כהן", "גדול"]) ∧
    (appointable 0 true = false ∧ appointable 1 true = false ∧ appointable 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 74).take 3 = ["אומנות", "נקיה", "וקלה"]) ∧
    (goodTrade true e = e ∧ goodTrade false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.CleanAndEasyTrade
