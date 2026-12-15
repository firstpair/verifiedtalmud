import VerifiedTalmud.Catalog
/-! 92a:10–11. The flag marks priests. Rabbi Yehuda equates all, Israelites and priests, in the one atonement of the scapegoat. Rabbi Shimon, taken as Rabbi Shimon bar Yoḥai since he speaks in a baraita, gives the priests the confession over the bull; the scapegoat atones for Israelites only. -/
namespace Talmud.ScapegoatForPriestsToo
open Catalog

def paragraph10 : List String := ["הושוו", "כולן", "לכפרה", "אחת", "שמתכפרין", "בשעיר", "המשתלח", "דברי", "רבי", "יהודה"]
def paragraph11 : List String := ["רבי", "שמעון", "אומר", "כשם", "שדם", "שעיר", "הנעשה", "בפנים", "מכפר", "על", "ישראל", "על", "טומאת", "מקדש", "וקדשיו", "כך", "דם", "הפר", "מכפר", "על", "הכהנים", "על", "טומאת", "מקדש", "וקדשיו", "כשם", "שוידוי", "של", "שעיר", "המשתלח", "מכפר", "על", "ישראל", "בשאר", "עבירות", "כך", "וידוי", "של", "פר", "מכפר", "על", "הכהנים", "בשאר", "עבירות"]

def words : List String := paragraph10 ++ paragraph11
abbrev viaScapegoat (sage : Person) (priest : Bool) : Bool := !priest || decide (sage = «rabbi-yehudah-b-ilai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 10 = ["הושוו", "כולן", "לכפרה", "אחת", "שמתכפרין", "בשעיר", "המשתלח", "דברי", "רבי", "יהודה"]) ∧
    (viaScapegoat «rabbi-yehudah-b-ilai» true = true ∧ viaScapegoat «rabbi-yehudah-b-ilai» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 9 = ["כך", "וידוי", "של", "פר", "מכפר", "על", "הכהנים", "בשאר", "עבירות"]) ∧
    (viaScapegoat «shimon-bar-yochai» true = false ∧ viaScapegoat «shimon-bar-yochai» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScapegoatForPriestsToo
