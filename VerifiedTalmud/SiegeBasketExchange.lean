import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 82b:16–17. The baraita places Hyrcanus inside and Aristobulus outside during the Hasmonean siege. Multiply the two stated dimensions. -/
namespace Talmud.SiegeBasketExchange
open Catalog

def paragraph16 : List String := ["אין", "מגדלין", "חזירים", "בכל", "מקום", "תנו", "רבנן", "כשצרו", "בית", "חשמונאי", "זה", "על", "זה", "היה", "הורקנוס", "מבפנים", "ואריסטובלוס", "מבחוץ", "ובכל", "יום", "היו", "משלשים", "להם", "בקופה", "דינרין", "והיו", "מעלין", "להם", "תמידים"]
def paragraph17 : List String := ["היה", "שם", "זקן", "אחד", "שהיה", "מכיר", "בחכמת", "יוונית", "אמר", "להם", "כל", "זמן", "שעוסקין", "בעבודה", "אין", "נמסרים", "בידכם", "למחר", "שילשלו", "דינרין", "בקופה", "והעלו", "להם", "חזיר", "כיון", "שהגיע", "לחצי", "החומה", "נעץ", "צפרניו", "בחומה", "ונזדעזעה", "ארץ", "ישראל", "ארבע", "מאות", "פרסה", "על", "ארבע", "מאות", "פרסה"]

def words : List String := paragraph16 ++ paragraph17
abbrev outside (p : Person) : Bool := decide (p = «aristobulus»)

def inPassage (p : Person) : Bool :=
  if p = «aristobulus» then decide ((words.drop 16).take 1 = ["ואריסטובלוס"]) else
  false

theorem textualCase  :
    (inPassage «aristobulus» = true ∧
     (words.drop 16).take 2 = ["ואריסטובלוס", "מבחוץ"]) ∧
    (outside «aristobulus» = true ∧ ∀ p : Person, outside p = true → p = «aristobulus») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

theorem consequence  :
    (inPassage «aristobulus» = true ∧
     (words.drop 63).take 7 = ["ארבע", "מאות", "פרסה", "על", "ארבע", "מאות", "פרסה"]) ∧
    (400 * 400 = 160000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SiegeBasketExchange
