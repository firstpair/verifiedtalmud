import VerifiedTalmud.Catalog
/-! 10a:13–14. The first flag marks a sheet spread beneath the roofing, the second that it was spread for decoration. A sheet spread against falling leaves disqualifies. Rav Ḥisda: the mishna disqualifies only a sheet spread because of falling leaves; one spread to beautify the sukka does not count as roofing and the sukka is fit. -/
namespace Talmud.SheetSpreadForBeauty
open Catalog

def paragraph13 : List String := ["מתני׳", "פירס", "עליה", "סדין", "מפני", "החמה", "או", "תחתיה", "מפני", "הנשר", "או", "שפירס", "ע\"ג", "הקינוף", "פסולה", "אבל", "פורס", "הוא", "על", "גבי", "נקליטי", "המטה:"]
def paragraph14 : List String := ["גמ׳", "אמר", "רב", "חסדא", "לא", "שנו", "אלא", "מפני", "הנשר", "אבל", "לנאותה", "כשרה", "פשיטא", "מפני", "הנשר", "תנן", "מ\"ד", "הוא", "הדין", "דאפילו", "לנאותה", "והאי", "דקתני", "מפני", "הנשר", "אורחא", "דמילתא", "קתני", "קמ\"ל"]

def words : List String := paragraph13 ++ paragraph14
abbrev fitSukkah (sheetBelow forBeauty : Bool) := !sheetBelow || forBeauty

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 23).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 4 = ["או", "תחתיה", "מפני", "הנשר"]) ∧
    (fitSukkah s b = false ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 31).take 3 = ["אבל", "לנאותה", "כשרה"]) ∧
    (fitSukkah true true = true ∧ fitSukkah true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheetSpreadForBeauty
