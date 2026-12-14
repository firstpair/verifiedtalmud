import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:5–6. As dough for ḥalla must be yours, so must matza. The statement is given in the name of Rava or of Rav Yeimar bar Shelemya. The second flag marks the view that exempts it. The Sages hold it liable. -/
namespace Talmud.MatzaMustBeYours
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "ואיתימא", "רב", "יימר", "בר", "שלמיא", "אתיא", "לחם", "לחם", "כתיב", "הכא", "(דברים", "טז,", "ג)", "לחם", "עוני", "וכתיב", "התם", "(במדבר", "טו,", "יט)", "והיה", "באכלכם", "מלחם", "הארץ", "מה", "להלן", "משלכם", "אף", "כאן", "משלכם"]
def paragraph6 : List String := ["לימא", "מסייע", "ליה", "עיסה", "של", "מעשר", "שני", "פטורה", "מן", "החלה", "דברי", "ר\"מ", "וחכמים", "אומרים", "חייבת", "לימא", "מסייע", "היינו", "הך"]

def words : List String := paragraph5 ++ paragraph6
abbrev fulfils (own : Bool) := own
abbrev hallahDue (secondTithe exemptingView : Bool) := !(secondTithe && exemptingView)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "ואיתימא"]) else
  if p = «rav-yeimar-b-shelemya» then decide ((words.drop 4).take 3 = ["יימר", "בר", "שלמיא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yeimar-b-shelemya» = true ∧
     (words.drop 26).take 6 = ["מה", "להלן", "משלכם", "אף", "כאן", "משלכם"]) ∧
    (fulfils o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yeimar-b-shelemya» = true ∧
     (words.drop 35).take 7 = ["עיסה", "של", "מעשר", "שני", "פטורה", "מן", "החלה"]) ∧
    (hallahDue true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.MatzaMustBeYours
