import VerifiedTalmud.Catalog
/-! 49a:15–16. Code the diligent as 1, the expounders as 2 and men of deeds as 3. Rabbi Meir, Rabbi Akiva and Rabbi Yosei Ketanta in the same list are not linked: the first two are abbreviated, and the catalog has two entries for the last. Code the glory of wisdom as 4 and humility with fear of sin as 5. Rabbi is Rabbi Yehuda HaNasi. Rabbi Yishmael ben Pavi, named between them, is listed with the glory of the priesthood. -/
namespace Talmud.WhenTheSagesDiedTheyCeased
open Catalog

def paragraph15 : List String := ["משמת", "ר\"מ", "בטלו", "מושלי", "משלים", "משמת", "בן", "עזאי", "בטלו", "השקדנים", "משמת", "בן", "זומא", "בטלו", "הדרשנים", "משמת", "ר\"ע", "בטל", "כבוד", "התורה", "משמת", "ר'", "חנינא", "בן", "דוסא", "בטלו", "אנשי", "מעשה", "משמת", "ר'", "יוסי", "קטנתא", "פסקו", "חסידים", "ולמה", "נקרא", "שמו", "קטנתא", "שהיה", "קטנתא", "של", "חסידים"]
def paragraph16 : List String := ["משמת", "רבי", "יוחנן", "בן", "זכאי", "בטל", "זיו", "החכמה", "משמת", "ר\"ג", "הזקן", "בטל", "כבוד", "התורה", "ומתה", "טהרה", "ופרישות", "משמת", "רבי", "ישמעאל", "בן", "פאבי", "בטלה", "זיו", "הכהונה", "משמת", "רבי", "בטל", "ענוה", "ויראת", "חטא"]

def words : List String := paragraph15 ++ paragraph16
abbrev ceased (p : Person) : Nat := if p = «shimon-b-azzai» then 1 else if p = «shimon-b-zoma» then 2 else if p = «rabbi-chanina-b-dosa» then 3 else if p = «rabban-yochanan-b-zakkai» then 4 else if p = «rabi» then 5 else 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 6).take 2 = ["בן", "עזאי"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 11).take 2 = ["בן", "זומא"]) else
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 22).take 3 = ["חנינא", "בן", "דוסא"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 44).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «yishmael-ben-pavi» then decide ((words.drop 61).take 3 = ["ישמעאל", "בן", "פאבי"]) else
  if p = «rabi» then decide ((words.drop 68).take 2 = ["רבי", "בטל"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «yishmael-ben-pavi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 10 = ["משמת", "בן", "עזאי", "בטלו", "השקדנים", "משמת", "בן", "זומא", "בטלו", "הדרשנים"] ∧
     (words.drop 23).take 5 = ["בן", "דוסא", "בטלו", "אנשי", "מעשה"]) ∧
    (ceased «shimon-b-azzai» = 1 ∧ ceased «shimon-b-zoma» = 2 ∧ ceased «rabbi-chanina-b-dosa» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «yishmael-ben-pavi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 42).take 8 = ["משמת", "רבי", "יוחנן", "בן", "זכאי", "בטל", "זיו", "החכמה"] ∧
     (words.drop 67).take 6 = ["משמת", "רבי", "בטל", "ענוה", "ויראת", "חטא"]) ∧
    (ceased «rabban-yochanan-b-zakkai» = 4 ∧ ceased «rabi» = 5 ∧ ceased «rabban-yochanan-b-zakkai» < ceased «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenTheSagesDiedTheyCeased
