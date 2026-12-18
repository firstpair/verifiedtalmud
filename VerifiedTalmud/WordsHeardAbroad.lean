import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26a:17–20. Arabia (yovla, a ram), Galia (galmuda, a menstruating woman) and Africa (kesita, a coin): three places and three words. Rabbi heard kira for a sale in the sea towns; Reish Lakish heard ninfi for a bride and sekhvi for a rooster in Kan Nishrayya. Rav Yehuda gives the verse for sekhvi in Rav’s name. -/
namespace Talmud.WordsHeardAbroad
open Catalog

def paragraph17 : List String := ["מאי", "משמע", "דהאי", "יובלא", "לישנא", "דדכרא", "הוא", "דתניא", "אמר", "רבי", "עקיבא", "כשהלכתי", "לערביא", "היו", "קורין", "לדכרא", "יובלא"]
def paragraph18 : List String := ["ואמר", "ר\"ע", "כשהלכתי", "לגליא", "היו", "קורין", "לנדה", "גלמודה", "מאי", "גלמודה", "גמולה", "דא", "מבעלה", "ואמר", "ר\"ע", "כשהלכתי", "לאפריקי", "היו", "קורין", "למעה", "קשיטה", "למאי", "נפקא", "מינה", "לפרושי", "(בראשית", "לג,", "יט)", "מאה", "קשיטה", "דאורייתא", "מאה", "דנקי"]
def paragraph19 : List String := ["אמר", "רבי", "כשהלכתי", "לכרכי", "הים", "היו", "קורין", "למכירה", "כירה", "למאי", "נפקא", "מינה", "לפרושי", "(בראשית", "נ,", "ה)", "אשר", "כריתי", "לי"]
def paragraph20 : List String := ["אמר", "ר\"ש", "בן", "לקיש", "כשהלכתי", "לתחום", "קן", "נשרייא", "היו", "קורין", "לכלה", "נינפי", "ולתרנגול", "שכוי", "לכלה", "נינפי", "מאי", "קרא", "(תהלים", "מח,", "ג)", "יפה", "נוף", "משוש", "כל", "הארץ", "ולתרנגול", "שכוי", "אמר", "רב", "יהודה", "אמר", "רב", "ואיבעית", "אימא", "ריב\"ל", "מאי", "קרא", "(איוב", "לח,", "לו)", "מי", "שת", "בטוחות", "חכמה", "או", "מי", "נתן", "לשכוי", "בינה", "מי", "שת", "בטוחות", "חכמה", "אלו", "כליות", "או", "מי", "נתן", "לשכוי", "בינה", "זה", "תרנגול"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev placesVisited (p : Person) : Nat := if p = «rabbi-akiva» then 3 else if p = «rabi» then 1 else if p = «rabbi-shimon-b-lakish» then 1 else 0
abbrev wordsReported (p : Person) : Nat := if p = «rabbi-akiva» then 3 else if p = «rabi» then 1 else if p = «rabbi-shimon-b-lakish» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 4 = ["דתניא", "אמר", "רבי", "עקיבא"]) else
  if p = «rabi» then decide ((words.drop 50).take 3 = ["אמר", "רבי", "כשהלכתי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 70).take 4 = ["ר\"ש", "בן", "לקיש", "כשהלכתי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 97).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 99).take 3 = ["יהודה", "אמר", "רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((paragraph20.drop 35).take 1 = ["ריב\"ל"]) else
  false

theorem textualCase  :
    (participant «rabbi-yehoshua-b-levi» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 4 = ["ואמר", "ר\"ע", "כשהלכתי", "לגליא"] ∧
     (words.drop 30).take 4 = ["ואמר", "ר\"ע", "כשהלכתי", "לאפריקי"]) ∧
    (placesVisited «rabbi-akiva» = 3 ∧ wordsReported «rabbi-akiva» = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yehoshua-b-levi» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 77).take 6 = ["היו", "קורין", "לכלה", "נינפי", "ולתרנגול", "שכוי"]) ∧
    (wordsReported «rabi» = 1 ∧ wordsReported «rabbi-shimon-b-lakish» = 2 ∧ placesVisited «rabbi-shimon-b-lakish» = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WordsHeardAbroad
