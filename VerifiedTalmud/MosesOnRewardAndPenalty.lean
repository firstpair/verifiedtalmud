import VerifiedTalmud.Catalog
/-! 87a:8. In the first report penalty comes before reward. The alternate report reverses that order. Switching reports has the same effect on the topic as switching stages. The topic alone cannot identify the version without knowing the stage. Identical topics arise precisely when the stage and the version are both unchanged or both reversed. -/
namespace Talmud.MosesOnRewardAndPenalty
open Catalog

def words : List String := ["מה", "אמר", "לו", "הקב\"ה", "למשה", "ומה", "אמר", "להם", "משה", "לישראל", "ומה", "אמרו", "ישראל", "למשה", "ומה", "השיב", "משה", "לפני", "הגבורה", "זו", "מצות", "הגבלה", "דברי", "ר'", "יוסי", "בר", "יהודה", "רבי", "אומר", "בתחילה", "פירש", "עונשה", "דכתיב", "וישב", "משה", "דברים", "שמשבבין", "דעתו", "של", "אדם", "ולבסוף", "פירש", "מתן", "שכרה", "דכתיב", "ויגד", "משה", "דברים", "שמושכין", "לבו", "של", "אדם", "כאגדה", "ואיכא", "דאמרי", "בתחילה", "פירש", "מתן", "שכרה", "דכתיב", "וישב", "משה", "דברים", "שמשיבין", "דעתו", "של", "אדם", "ולבסוף", "פירש", "עונשה", "דכתיב", "ויגד", "משה", "דברים", "שקשין", "לאדם", "כגידין"]

inductive Theme where | reward | penalty deriving DecidableEq
def topic (alternate second : Bool) : Theme := if alternate == second then .penalty else .reward

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 8).take 1 = ["משה"]) else
  if p = «rabi» then decide ((words.drop 27).take 1 = ["רבי"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 27).take 5 = ["רבי", "אומר", "בתחילה", "פירש", "עונשה"] ∧
     (words.drop 40).take 4 = ["ולבסוף", "פירש", "מתן", "שכרה"] ∧
     (words.drop 53).take 6 = ["ואיכא", "דאמרי", "בתחילה", "פירש", "מתן", "שכרה"] ∧
     (words.drop 67).take 3 = ["ולבסוף", "פירש", "עונשה"]) ∧
    (topic (!a) s = topic a (!s) ∧ topic a true ≠ topic a false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (a s b t : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 33).take 7 = ["וישב", "משה", "דברים", "שמשבבין", "דעתו", "של", "אדם"] ∧
     (words.drop 71).take 6 = ["ויגד", "משה", "דברים", "שקשין", "לאדם", "כגידין"]) ∧
    (topic a s = topic b t ↔ (a = b ↔ s = t)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases b <;> cases t <;> decide

end Talmud.MosesOnRewardAndPenalty
