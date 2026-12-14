import VerifiedTalmud.Catalog
/-! 43b:4–6. The flags mark slaughter by a non-priest, the red heifer, and Rabbi Yoḥanan’s view. Rabbi Yoḥanan: nowhere is slaughter by a non-priest invalid. Rabbi Asi, who reports the study of Rabbi Yoḥanan and Reish Lakish, is taken as rabbi-assi. His own teacher, Rabbi Shimon ben Yehotzadak, invalidated a non-priest’s slaughter of the heifer; Rabbi Yoḥanan held it valid. -/
namespace Talmud.NonPriestSlaughteringTheRedHeifer
open Catalog

def paragraph4 : List String := ["אמר", "ר'", "אסי", "כי", "הוו", "בה", "ר'", "יוחנן", "וריש", "לקיש", "בפרה", "לא", "מסקי", "מינה", "אלא", "כמאי", "דמסיק", "תעלא", "מבי", "כרבא", "אלא", "אמרי", "משמע", "מוציא", "מיד", "משמע", "ומשמע", "ממילא"]
def paragraph5 : List String := ["תני", "תנא", "קמיה", "דר'", "יוחנן", "כל", "השחיטות", "כשירות", "בזר", "חוץ", "משל", "פרה", "אמר", "ליה", "ר'", "יוחנן", "פוק", "תני", "לברא", "לא", "מצינו", "שחיטה", "בזר", "פסולה"]
def paragraph6 : List String := ["ור'", "יוחנן", "לא", "מיבעיא", "לתנא", "דלא", "ציית", "אלא", "אפי'", "לרביה", "לא", "ציית", "דאמר", "ר'", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "שחיטת", "פרה", "בזר", "פסולה", "ואני", "אומר", "כשירה", "לא", "מצינו", "שחיטה", "שפסולה", "בזר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev slaughterValid (nonPriest redHeifer yohananView : Bool) := !nonPriest || !redHeifer || yohananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 4 = ["אמר", "ר'", "אסי", "כי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 3 = ["דר'", "יוחנן", "כל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 3 = ["וריש", "לקיש", "בפרה"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 68).take 3 = ["ר\"ש", "בן", "יהוצדק"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 47).take 5 = ["לא", "מצינו", "שחיטה", "בזר", "פסולה"]) ∧
    (slaughterValid true r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 71).take 7 = ["שחיטת", "פרה", "בזר", "פסולה", "ואני", "אומר", "כשירה"]) ∧
    (slaughterValid true true false = false ∧ slaughterValid true true true = true ∧ slaughterValid false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonPriestSlaughteringTheRedHeifer
