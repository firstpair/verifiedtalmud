import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReinReports
open Catalog
set_option autoImplicit false

def testimony (p : Person) (s a w : Prop) := p=«shmuel-(amora)» ∧ ((w → a) ∧ (a → s))

def attribution13 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "אסי", "הא", "דרב", "שמואל", "בר", "יהודה", "לא", "צריכא", "מדרב", "דימי", "נפקא", "דאי", "ס\"ד", "דרב", "דימי", "נמשכין", "קאמר", "מדרב", "יהודה", "אמר", "שמואל", "נפקא"]
def attribution14 : List String := ["דאמר", "רב", "יהודה", "אמר", "שמואל", "מחליפין", "היו", "לפני", "רבי", "של", "זו", "בזו", "מהו", "אמר", "לפניו", "ר'", "ישמעאל", "בר'", "יוסי", "כך", "אמר", "אבא", "ארבע", "בהמות", "יוצאת", "באפסר", "הסוס", "והפרד", "והגמל", "והחמור"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution13.drop 3).take 2 = ["דרב", "אסי"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((attribution13.drop 6).take 4 = ["דרב", "שמואל", "בר", "יהודה"]) else
  if p = «rav-dimi» then decide ((attribution13.drop 12).take 2 = ["מדרב", "דימי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution14.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rabi» then decide ((attribution14.drop 7).take 2 = ["לפני", "רבי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((attribution14.drop 16).take 2 = ["ישמעאל", "בר'"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution14.drop 18).take 4 = ["יוסי", "כך", "אמר", "אבא"]) else
  false

theorem ordered (s a w : Prop) (h : testimony «shmuel-(amora)» s a w) : (participant «rav-assi» = true ∧
     participant «rav-shmuel-b-yehudah» = true ∧
     participant «rav-dimi» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    ((w → s) ∧ (¬s → ¬a ∧ ¬w)) := by
  refine ⟨by decide, ?_⟩
  unfold testimony at *
  grind

theorem missing : (participant «rav-assi» = true ∧
     participant «rav-shmuel-b-yehudah» = true ∧
     participant «rav-dimi» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (testimony «shmuel-(amora)» True False False ∧ testimony «shmuel-(amora)» True True False ∧ ¬testimony «shmuel-(amora)» True False True) := by
  refine ⟨by decide, ?_⟩
  unfold testimony at *
  grind

end Talmud.ReinReports
