import VerifiedTalmud.Catalog
/-! 23a:10. Use the two distinctions in the discussion of Rabbi Yosei son of Rabbi Yehuda. In this comparison one case supplies recognized lineage, the other participation in commandments. Choosing either feature as decisive reverses the classification. Take the first maternal case to be covered by Exodus. The second case now has its own derivation, making the result independent of an attempted analogy. -/
namespace Talmud.WhyTwoMaternalCasesNeedSources
open Catalog

def words : List String := ["ורבנן", "אשכחן", "שפחה", "עובדת", "כוכבים", "מנא", "להו", "וכ\"ת", "נילף", "משפחה", "הנהו", "מצרך", "צריכי"]
def context23ap8 : List String := ["ורבי", "יוסי", "בר'", "יהודה", "חד", "בשפחה", "וחד", "בעובדת", "כוכבים", "וצריכי", "דאי", "אשמעינן", "שפחה", "משום", "דאין", "לה", "חייס", "אבל", "עובדת", "כוכבים", "דאית", "לה", "חייס", "אימא", "לא"]
def context23ap11 : List String := ["א\"ר", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "אמר", "קרא", "(דברים", "ז,", "ד)", "כי", "יסיר", "את", "בנך", "מאחרי", "בנך", "מישראלית", "קרוי", "בנך", "ואין", "בנך", "הבא", "מן", "העובדת", "כוכבים", "קרוי", "בנך", "אלא", "בנה"]
def context23ap7 : List String := ["ורבנן", "למעוטי", "שפחה", "ועובדת", "כוכבים", "מנא", "להו", "נפקא", "להו", "(שמות", "כא,", "ד)", "מהאשה", "וילדיה", "תהיה", "לאדוניה"]
def context23ap9 : List String := ["ואי", "אשמעינן", "עובדת", "כוכבים", "משום", "דלא", "שייכא", "במצות", "אבל", "שפחה", "דשייכא", "במצות", "אימא", "לא", "צריכא"]


def fits (lineage duties useLineage : Bool) :=
  if useLineage then lineage else duties

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((context23ap8.drop 1).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context23ap11.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((context23ap11.drop 4).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem twoDifferences (useLineage : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (context23ap7.drop 12).take 4 = ["מהאשה", "וילדיה", "תהיה", "לאדוניה"] ∧
     (context23ap9.drop 8).take 4 = ["אבל", "שפחה", "דשייכא", "במצות"] ∧
     (words.drop 7).take 6 = ["וכ\"ת", "נילף", "משפחה", "הנהו", "מצרך", "צריכי"]) ∧
    (fits true false useLineage ≠ fits false true useLineage ∧ fits true false useLineage = fits false true (!useLineage)) := by
  refine ⟨by decide, ?_⟩
  cases useLineage <;> decide

theorem independentDerivation (first analogy : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context23ap7.drop 12).take 4 = ["מהאשה", "וילדיה", "תהיה", "לאדוניה"] ∧
     (words.drop 0).take 7 = ["ורבנן", "אשכחן", "שפחה", "עובדת", "כוכבים", "מנא", "להו"]) ∧
    ((first && (analogy || true)) = first ∧ (first && analogy) ≠ first ↔ first = true ∧ analogy = false) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases analogy <;> decide

end Talmud.WhyTwoMaternalCasesNeedSources
