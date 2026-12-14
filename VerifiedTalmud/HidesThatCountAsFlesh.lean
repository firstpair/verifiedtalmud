import VerifiedTalmud.Catalog
/-! 122b:7–9. Elazar ben Yehuda of Avlum in the name of Rabbi Yaakov, and Rabbi Shimon ben Yehuda of Kefar Ikom in the name of Rabbi Shimon, count these hides as flesh. Intent beyond the place only disqualifies. Rav says the hooves themselves; Rabbi Ḥanina, taken as bar Ḥama, says the knee joint sold with the head. -/
namespace Talmud.HidesThatCountAsFlesh
open Catalog

def paragraph7 : List String := ["אלעזר", "בן", "יהודה", "איש", "אבלום", "אומר", "משום", "ר'", "יעקב", "וכן", "היה", "ר'", "שמעון", "בן", "יהודה", "איש", "כפר", "עיכום", "אומר", "משום", "רבי", "שמעון", "אחד", "עור", "פרסות", "ואחד", "עור", "הראש", "של", "עגל", "הרך", "ואחד", "עור", "של", "תחת", "האליה", "וכל", "שמנו", "חכמים", "גבי", "טומאה", "שעורותיהן", "כבשרן", "להביא", "עור", "של", "בית", "הבושת"]
def paragraph8 : List String := ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת:"]
def paragraph9 : List String := ["ועור", "בית", "הפרסות:", "מאי", "בית", "הפרסות", "רב", "אמר", "בית", "הפרסות", "ממש", "רבי", "חנינא", "אמר", "רכובה", "הנמכרת", "עם", "הראש:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev karet (beyondItsTime skinCountsAsFlesh : Bool) := beyondItsTime && skinCountsAsFlesh
abbrev hoofHide (p : Person) : Option String := if p = «rav» then some "בית הפרסות ממש" else if p = «rabbi-chanina-b-chama» then some "רכובה הנמכרת עם הראש" else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 12).take 6 = ["שמעון", "בן", "יהודה", "איש", "כפר", "עיכום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 3 = ["משום", "רבי", "שמעון"]) else
  if p = «rav» then decide ((words.drop 66).take 5 = ["רב", "אמר", "בית", "הפרסות", "ממש"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 71).take 4 = ["רבי", "חנינא", "אמר", "רכובה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 41).take 2 = ["שעורותיהן", "כבשרן"] ∧
     (words.drop 54).take 6 = ["חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת:"]) ∧
    (karet t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 66).take 12 = ["רב", "אמר", "בית", "הפרסות", "ממש", "רבי", "חנינא", "אמר", "רכובה", "הנמכרת", "עם", "הראש:"]) ∧
    (hoofHide «rav» = some "בית הפרסות ממש" ∧ hoofHide «rabbi-chanina-b-chama» = some "רכובה הנמכרת עם הראש") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HidesThatCountAsFlesh
