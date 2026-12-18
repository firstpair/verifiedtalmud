import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MalkiyuAttribution
open Catalog

/- SOURCE: Ketubot 61b:4–7.
MODELING: Listed denotes inclusion in the first group credited to Malkiyu. Tannaitic denotes a comment on Mishnah or baraita. Rav Pappa assigns such comments to Malkiya rather than Malkiyu. -/

def enumeration (listed : Prop) (malkiyu : Prop) := malkiyu ↔ listed

def criterion (p : Person) (tannaitic : Prop) (malkiyu : Prop) := p=«rav-pappa» ∧ (malkiyu ↔ ¬tannaitic)

def attribution4 : List String := ["ר'", "אליעזר", "אומר", "אפילו", "הכניסה", "לו", "מאה", "שפחות:", "אמר", "רב", "מלכיו", "אמר", "רב", "אדא", "בר", "אהבה", "הלכה", "כרבי", "אליעזר"]
def attribution5 : List String := ["אמר", "רבי", "חנינא", "בריה", "דרב", "איקא", "שפוד", "שפחות", "וגומות", "רב", "מלכיו"]
def attribution6 : List String := ["בלורית", "אפר", "מקלה", "וגבינה", "רב", "מלכיא"]

def participant (p : Person) : Bool :=
  if p = «rav-malkiyu» then decide ((attribution4.drop 8).take 3 = ["אמר", "רב", "מלכיו"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution4.drop 12).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution4.drop 16).take 3 = ["הלכה", "כרבי", "אליעזר"]) else
  if p = «rav-hanina-b-rav-ika» then decide ((attribution5.drop 1).take 5 = ["רבי", "חנינא", "בריה", "דרב", "איקא"]) else
  if p = «rav-malkiya» then decide ((attribution6.drop 4).take 2 = ["רב", "מלכיא"]) else
  false

theorem conflictDetector (listed : Prop) (tannaitic : Prop) (malkiyu : Prop) : (participant «rav-malkiyu» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rav-hanina-b-rav-ika» = true ∧
     participant «rav-malkiya» = true) ∧
    (enumeration listed malkiyu → (¬criterion «rav-pappa» tannaitic malkiyu ↔ (listed ↔ tannaitic))) := by
  refine ⟨by decide, ?_⟩
  unfold enumeration criterion at *
  grind

theorem maidservantsCase (listed : Prop) (tannaitic : Prop) (malkiyu : Prop) : (participant «rav-malkiyu» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rav-hanina-b-rav-ika» = true ∧
     participant «rav-malkiya» = true) ∧
    (listed → tannaitic → ((enumeration listed malkiyu ∨ criterion «rav-pappa» tannaitic malkiyu) ∧ ¬(enumeration listed malkiyu ∧ criterion «rav-pappa» tannaitic malkiyu))) := by
  refine ⟨by decide, ?_⟩
  unfold enumeration criterion at *
  grind

end Talmud.MalkiyuAttribution
