import VerifiedTalmud.Catalog
/-! 44a:6–7. The flags mark Achan’s sin and that the woman was betrothed. “Wanton deed” is said of both, so the sin was with a betrothed maiden. The flags mark that Achan’s case is like the betrothed maiden’s and Ravina’s point. His judgment, too, is stoning. -/
namespace Talmud.AchanAndTheBetrothedMaiden
open Catalog

def paragraph6 : List String := ["(יהושע", "ז,", "טו)", "וכי", "עשה", "נבלה", "בישראל", "א\"ר", "אבא", "בר", "זבדא", "מלמד", "שבעל", "עכן", "נערה", "המאורסה", "כתיב", "הכא", "וכי", "עשה", "נבלה", "וכתיב", "התם", "(דברים", "כב,", "כא)", "כי", "עשתה", "נבלה", "בישראל"]
def paragraph7 : List String := ["פשיטא", "מהו", "דתימא", "כולי", "האי", "לא", "פקר", "נפשיה", "קמ\"ל", "רבינא", "אמר", "דיניה", "כנערה", "המאורסה", "דבסקילה"]

def words : List String := paragraph6 ++ paragraph7
abbrev nevala (achanSin betrothed : Bool) : Bool := achanSin && betrothed
abbrev byStoning (likeBetrothed ravinaPoint : Bool) : Bool := likeBetrothed && ravinaPoint

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 8).take 4 = ["אבא", "בר", "זבדא", "מלמד"]) else
  if p = «achan» then decide ((words.drop 12).take 3 = ["שבעל", "עכן", "נערה"]) else
  if p = «ravina-(i)» then decide ((words.drop 39).take 3 = ["רבינא", "אמר", "דיניה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «achan» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 7 = ["כתיב", "הכא", "וכי", "עשה", "נבלה", "וכתיב", "התם"]) ∧
    (nevala true true = true ∧ nevala true false = false ∧ nevala false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «achan» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 41).take 4 = ["דיניה", "כנערה", "המאורסה", "דבסקילה"]) ∧
    (byStoning true true = true ∧ byStoning l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AchanAndTheBetrothedMaiden
