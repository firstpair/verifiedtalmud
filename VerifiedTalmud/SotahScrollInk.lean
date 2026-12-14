import VerifiedTalmud.Catalog
/-! 13a:16–17. The flags mark a passage about the suspected wife and one written in the Temple. The first report is Rabbi Yehuda’s, the second Rabbi Yaakov’s. The difference named in the passage is a Torah scroll used for the erasure, which lies outside the Temple scroll. -/
namespace Talmud.SotahScrollInk
open Catalog

def paragraph16 : List String := ["תניא", "רבי", "יהודה", "אומר", "ר\"מ", "היה", "אומר", "לכל", "מטילין", "קנקנתום", "לתוך", "הדיו", "חוץ", "מפרשת", "סוטה", "ורבי", "יעקב", "אומר", "משמו", "חוץ", "מפרשת", "סוטה", "שבמקדש"]
def paragraph17 : List String := ["מאי", "בינייהו", "אמר", "רב", "ירמיה", "למחוק", "לה", "מן", "התורה", "איכא", "בינייהו"]

def words : List String := paragraph16 ++ paragraph17
abbrev firstBars (sotah _temple : Bool) := sotah
abbrev secondBars (sotah temple : Bool) := sotah && temple

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 3 = ["חוץ", "מפרשת", "סוטה"] ∧
     (words.drop 19).take 4 = ["חוץ", "מפרשת", "סוטה", "שבמקדש"]) ∧
    (firstBars s t ≠ secondBars s t ↔ s = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 6 = ["למחוק", "לה", "מן", "התורה", "איכא", "בינייהו"]) ∧
    (secondBars s t = true → firstBars s t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.SotahScrollInk
