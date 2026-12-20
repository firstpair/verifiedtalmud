import VerifiedTalmud.Catalog
/-! 24b:17. Rabban Shimon ben Gamliel can assign a separate role to the suffix. Distinguish treating the affected organ from intending harm. The medical example separates the rules when treatment was deliberate but the harm was not. In Rabbi Elazar’s example, the affected organ was not the target of the act. On that premise the two tests agree on exemption despite their different treatment of the wording. -/
namespace Talmud.TheSuffixAndTheIntendedAct
open Catalog

def words : List String := ["ואידך", "מושחת", "שחתה", "נפקא", "ואידך", "שחת", "שחתה", "לא", "דריש"]
def context24bp15 : List String := ["תנו", "רבנן", "הרי", "שהיה", "רבו", "רופא", "ואמר", "לו", "לכחול", "לו", "עינו", "וסמאה", "לחתור", "לו", "שינו", "והפילה", "שיחק", "באדון", "ויצא", "לחירות", "רשב\"ג", "אומר", "(שמות", "כא,", "כו)", "ושחתה", "עד", "שיתכוין", "לשחתה"]
def context24bp16 : List String := ["ורבנן", "האי", "ושחתה", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לכדתניא", "ר\"א", "אומר", "הרי", "שהושיט", "ידו", "למעי", "שפחתו", "וסימא", "עובר", "שבמעיה", "פטור", "מ\"ט", "דאמר", "קרא", "ושחתה", "עד", "שיכוין", "לשחתה"]


def consequence (strict intendedPart meantInjury : Bool) :=
  intendedPart && (!strict || meantInjury)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context24bp15.drop 20).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context24bp16.drop 9).take 2 = ["ר\"א", "אומר"]) else
  false

theorem extraReading (t i : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context24bp15.drop 26).take 3 = ["עד", "שיתכוין", "לשחתה"] ∧
     (words.drop 1).take 3 = ["מושחת", "שחתה", "נפקא"]) ∧
    (consequence true t i ≠ consequence false t i ↔ t = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases i <;> decide

theorem sharedCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context24bp16.drop 16).take 4 = ["וסימא", "עובר", "שבמעיה", "פטור"] ∧
     (words.drop 4).take 5 = ["ואידך", "שחת", "שחתה", "לא", "דריש"]) ∧
    (consequence s false false = false ∧ (consequence s true false ≠ consequence s false false ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheSuffixAndTheIntendedAct
