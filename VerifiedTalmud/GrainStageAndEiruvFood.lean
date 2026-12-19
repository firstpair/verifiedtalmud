import VerifiedTalmud.Catalog
/-! 31b:6–8. Rabbi Abbahu reports Reish Lakish. Rav Pappa’s question to Abaye contrasts ears and a finished heap. Model only the great teruma requirement for the lot in question. Take redemption by principal as sufficient even while the fifth is outstanding. An independent rabbinic tevel restriction, as in the closed pot example, still bars use. -/
namespace Talmud.GrainStageAndEiruvFood
open Catalog

def paragraph6 : List String := ["ומה", "ראית", "האי", "אידגן", "והאי", "לא", "אידגן:"]
def paragraph7 : List String := ["ובמעשר", "שני", "והקדש", "שנפדו:", "פשיטא", "לא", "צריכא", "שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש", "וקמ\"ל", "דאין", "החומש", "מעכב:"]
def paragraph8 : List String := ["אבל", "לא", "בטבל:", "פשיטא", "לא", "צריכא", "בטבל", "טבול", "מדרבנן", "וכגון", "שזרעו", "בעציץ", "שאינו", "נקוב:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def context31bp4 : List String := ["וכדר'", "אבהו", "אמר", "ריש", "לקיש", "דאמר", "ר'", "אבהו", "אמר", "ריש", "לקיש", "מעשר", "ראשון", "שהקדימו", "בשבלין", "פטור", "מתרומה", "גדולה", "שנאמר", "(במדבר", "יח,", "כו)", "והרמותם", "ממנו", "תרומת", "ה'", "מעשר", "מן", "המעשר", "מעשר", "מן", "המעשר", "אמרתי", "לך", "ולא", "תרומה", "גדולה", "ותרומת", "מעשר", "מן", "המעשר"]
def context31bp5 : List String := ["א\"ל", "רב", "פפא", "לאביי", "אי", "הכי", "אפילו", "הקדימו", "בכרי", "נמי", "א\"ל", "עליך", "אמר", "קרא", "(במדבר", "יח,", "כח)", "מכל", "מעשרותיכם", "תרימו", "את", "כל", "תרומת", "ה'"]
def owes (leviteFirst finished : Bool) := !leviteFirst || finished
def food (redeemed rabbinicTevel : Bool) := redeemed && !rabbinicTevel
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context31bp4.drop 5).take 3 = ["דאמר", "ר'", "אבהו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context31bp4.drop 2).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rav-pappa» then decide ((context31bp5.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((context31bp5.drop 3).take 1 = ["לאביי"]) else
  false

theorem textualCase (finished : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["ומה", "ראית", "האי", "אידגן", "והאי", "לא", "אידגן:"]) ∧
    (((context31bp4.drop 11).take 7 = ["מעשר", "ראשון", "שהקדימו", "בשבלין", "פטור", "מתרומה", "גדולה"] ∧ (context31bp5.drop 6).take 4 = ["אפילו", "הקדימו", "בכרי", "נמי"]) ∧ (owes true finished ≠ owes false finished ↔ finished = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases finished <;> decide

theorem consequence (paid : Bool) :
    ((words.drop 7).take 4 = ["ובמעשר", "שני", "והקדש", "שנפדו:"] ∧
     (words.drop 14).take 7 = ["שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש"] ∧
     (words.drop 31).take 3 = ["בטבל", "טבול", "מדרבנן"] ∧
     (words.drop 35).take 4 = ["שזרעו", "בעציץ", "שאינו", "נקוב:"]) ∧
    ((food paid false = true ↔ paid = true) ∧ food paid true = false) := by
  refine ⟨by decide, ?_⟩
  cases paid <;> decide

end Talmud.GrainStageAndEiruvFood
