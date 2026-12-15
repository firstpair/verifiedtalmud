import VerifiedTalmud.Catalog
/-! 73b:1–2. The first view (Rabbi Yehuda’s, on the previous page) treats her as a married woman in all respects; Rabbi Yosei says she is in doubt, divorced and not divorced. Rabbi Yosei of the mishna is the Tanna ben Ḥalafta. Flags: Rabbi Yosei’s view; the interim period. The Rabbis suspect promiscuity but not betrothal; Rabbi Yosei son of Rabbi Yehuda suspects betrothal too. Flags: his view; seclusion. -/
namespace Talmud.SecludedAfterTheConditionalBill
open Catalog

def paragraph1 : List String := ["כאשת", "איש", "לכל", "דבריה", "רבי", "יוסי", "אומר", "מגורשת", "ואינה", "מגורשת:"]
def paragraph2 : List String := ["גמ׳", "ת\"ר", "ראוה", "שנתייחדה", "עמו", "באפילה", "או", "שישנה", "עמו", "תחת", "מרגלות", "המטה", "אין", "חוששין", "שמא", "נתעסקו", "בדבר", "אחר", "וחוששין", "משום", "זנות", "ואין", "חוששין", "משום", "קדושין", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "אף", "חוששין", "משום", "קידושין"]

def words : List String := paragraph1 ++ paragraph2
abbrev interimMarried (yoseView interim : Bool) : Bool := interim && !yoseView
abbrev betrothalFeared (yoseBYehuda secluded : Bool) : Bool := yoseBYehuda && secluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 35).take 5 = ["רבי", "יוסי", "ברבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 4).take 6 = ["רבי", "יוסי", "אומר", "מגורשת", "ואינה", "מגורשת:"]) ∧
    (interimMarried false true = true ∧ interimMarried true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 40).take 4 = ["אף", "חוששין", "משום", "קידושין"]) ∧
    (betrothalFeared true true = true ∧ betrothalFeared false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecludedAfterTheConditionalBill
