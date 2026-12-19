import VerifiedTalmud.Catalog
/-! 9b:6–7. Abstract the shepherd’s account into five ordered events. The reflection provokes the rebuke and the last step is his vow to shave for Heaven. The test concerns the order reported by the southern visitor. Keep Shimon HaTzaddik’s one reported exception separate from his wish that the visitor’s motive be widely imitated. Test the case combining the exceptional reception with the dedication in the closing verse. -/
namespace Talmud.TheShepherdAndHisReflection
open Catalog

def paragraph6 : List String := ["אמר", "לי", "רועה", "הייתי", "לאבא", "בעירי", "הלכתי", "למלאות", "מים", "מן", "המעיין", "ונסתכלתי", "בבבואה", "שלי", "ופחז", "עלי", "יצרי", "ובקש", "לטורדני", "מן", "העולם", "אמרתי", "לו", "רשע", "למה", "אתה", "מתגאה", "בעולם", "שאינו", "שלך", "במי", "שהוא", "עתיד", "להיות", "רימה", "ותולעה", "העבודה", "שאגלחך", "לשמים"]
def paragraph7 : List String := ["מיד", "עמדתי", "ונשקתיו", "על", "ראשו.", "אמרתי", "לו", "בני", "כמוך", "ירבו", "גוזרי", "נזירות", "בישראל", "עליך", "הכתוב", "אומר", "איש", "כי", "יפליא", "לנדור", "נדר", "נזיר", "להזיר", "לה'"]

def words : List String := paragraph6 ++ paragraph7
def context9bp5 : List String := ["דתניא", "אמר", "(רבי)", "שמעון", "הצדיק", "מימי", "לא", "אכלתי", "אשם", "נזיר", "טמא", "אלא", "אחד", "פעם", "אחת", "בא", "אדם", "אחד", "נזיר", "מן", "הדרום", "וראיתיו", "שהוא", "יפה", "עינים", "וטוב", "רואי", "וקווצותיו", "סדורות", "לו", "תלתלים", "אמרתי", "לו", "בני", "מה", "ראית", "להשחית", "את", "שערך", "זה", "הנאה"]
inductive Episode where
  | shepherd | spring | reflection | rebuke | dedication
  deriving DecidableEq
def narrative := [Episode.shepherd, .spring, .reflection, .rebuke, .dedication]
def application (exceptional dedicated : Bool) := exceptional && dedicated
def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((context9bp5.drop 3).take 2 = ["שמעון", "הצדיק"]) else
  false

theorem textualCase  :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 2).take 4 = ["רועה", "הייתי", "לאבא", "בעירי"] ∧
     (words.drop 11).take 3 = ["ונסתכלתי", "בבבואה", "שלי"] ∧
     (words.drop 21).take 3 = ["אמרתי", "לו", "רשע"] ∧
     (words.drop 36).take 3 = ["העבודה", "שאגלחך", "לשמים"]) ∧
    (((context9bp5.drop 18).take 3 = ["נזיר", "מן", "הדרום"]) ∧ (narrative.drop 2 = [.reflection, .rebuke, .dedication] ∧ narrative.Nodup)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 39).take 3 = ["מיד", "עמדתי", "ונשקתיו"] ∧
     (words.drop 47).take 5 = ["כמוך", "ירבו", "גוזרי", "נזירות", "בישראל"] ∧
     (words.drop 61).take 2 = ["להזיר", "לה'"]) ∧
    (((context9bp5.drop 6).take 7 = ["לא", "אכלתי", "אשם", "נזיר", "טמא", "אלא", "אחד"]) ∧ (application true d = d ∧ application false d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheShepherdAndHisReflection
