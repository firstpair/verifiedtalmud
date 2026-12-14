import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7b:8–10. The first flag records that the curtain is a partition; the second that the Torah calls it roofing. Both together yield the rule that a partition must be like roofing. The list has one entry for each authority Abaye names: Rabbi, Rabbi Yoshiya, Rabbi Yehuda, Rabbi Shimon, Rabban Gamliel, Beit Shammai, Rabbi Eliezer and Aḥerim. -/
namespace Talmud.PartitionCalledRoofing
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יימר", "בר", "שלמיה", "משמיה", "דאביי", "מ\"ט", "דרבי", "יאשיה", "דכתיב", "(שמות", "מ,", "ג)", "וסכות", "על", "הארון", "את", "הפרוכת", "פרוכת", "מחיצה", "וקא", "קרייה", "רחמנא", "סככה", "אלמא", "מחיצה", "כסכך", "בעינן"]
def paragraph9 : List String := ["ורבנן", "ההוא", "דניכוף", "ביה", "פורתא", "דמחזי", "כסכך"]
def paragraph10 : List String := ["אמר", "אביי", "רבי", "ור'", "יאשיה", "ורבי", "יהודה", "ורבי", "שמעון", "ורבן", "גמליאל", "ובית", "שמאי", "ורבי", "אליעזר", "ואחרים", "כולהו", "סבירא", "להו", "סוכה", "דירת", "קבע", "בעינן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev roofLike (partition calledRoofing : Bool) := partition && calledRoofing
abbrev listed : List String := ["רבי","יאשיה","יהודה","שמעון","גמליאל","שמאי","אליעזר","אחרים"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar-b-shelemya» then decide ((words.drop 2).take 3 = ["יימר", "בר", "שלמיה"]) else
  if p = «abaye» then decide ((words.drop 5).take 2 = ["משמיה", "דאביי"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 8).take 2 = ["דרבי", "יאשיה"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 19).take 6 = ["פרוכת", "מחיצה", "וקא", "קרייה", "רחמנא", "סככה"]) ∧
    (roofLike p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 52).take 7 = ["כולהו", "סבירא", "להו", "סוכה", "דירת", "קבע", "בעינן"]) ∧
    (listed.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartitionCalledRoofing
