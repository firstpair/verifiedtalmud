import VerifiedTalmud.Catalog
/-! 16b:6–7. The first flag marks a slave, the second a virtuous one. Condolences are not accepted for slaves, but Rabban Gamliel explained that Tavi was virtuous and unlike other slaves. The first flag marks that the groom wishes to recite, the second Rabban Shimon ben Gamliel’s view. The first tanna lets him recite; Rabban Shimon ben Gamliel says not everyone who wishes to take the name may do so. He is taken as Rabban Shimon ben Gamliel II, son of Rabban Gamliel of Yavneh, as in the Mishna of Berakhot. -/
namespace Talmud.GroomWhoWishesToRecite
open Catalog

def paragraph6 : List String := ["וכשמת", "טבי", "עבדו", "קבל", "עליו", "תנחומין", "אמרו", "לו", "תלמידיו", "למדתנו", "רבינו", "שאין", "מקבלין", "תנחומין", "על", "העבדים", "אמר", "להם", "אין", "טבי", "עבדי", "כשאר", "כל", "העבדים", "כשר", "היה"]
def paragraph7 : List String := ["חתן", "אם", "רוצה", "לקרות", "קרית", "שמע", "לילה", "הראשון", "קורא", "רבן", "שמעון", "בן", "גמליאל", "אומר", "לא", "כל", "הרוצה", "ליטול", "את", "השם", "יטול:"]

def words : List String := paragraph6 ++ paragraph7
abbrev condolences (slave virtuous : Bool) := !slave || virtuous
abbrev groomRecites (wants shimonView : Bool) := wants && !shimonView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 35).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 8 = ["אין", "טבי", "עבדי", "כשאר", "כל", "העבדים", "כשר", "היה"]) ∧
    (condolences true true = true ∧ condolences true false = false ∧ condolences false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 40).take 6 = ["לא", "כל", "הרוצה", "ליטול", "את", "השם"]) ∧
    (groomRecites true false = true ∧ groomRecites true true = false ∧ groomRecites false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GroomWhoWishesToRecite
