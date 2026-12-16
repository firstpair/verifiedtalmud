import VerifiedTalmud.Catalog
/-! 47a:4–6. Hold subsequent worship fixed. Initial planting for worship and Rabbi Yose bar Yehuda’s stricter view each furnish a bar even to ordinary use. The difference appears only for the tree originally planted without that purpose. The fitness of its branch for the commandment remains a question. -/
namespace Talmud.TheNarrowedQuestionAboutThePalmBranch
open Catalog

def paragraph4 : List String := ["בעי", "ר\"ל", "המשתחוה", "לדקל", "לולבו", "מהו", "למצוה"]
def paragraph5 : List String := ["באילן", "שנטעו", "מתחלה", "לכך", "לא", "תיבעי", "לך", "דאפילו", "להדיוט", "נמי", "אסור", "כי", "תיבעי", "לך", "באילן", "שנטעו", "ולבסוף", "עבדו"]
def paragraph6 : List String := ["ואליבא", "דרבי", "יוסי", "בר", "יהודה", "לא", "תיבעי", "לך", "דאפי'", "להדיוט", "נמי", "אסור", "כי", "תיבעי", "לך", "אליבא", "דרבנן", "לענין", "מצוה", "מאי", "מי", "מאיס", "כלפי", "גבוה", "או", "לא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev ordinaryBar111 (initial yose : Bool) := initial || yose
abbrev open111 (initial yose : Bool) := !ordinaryBar111 initial yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 26).take 4 = ["דרבי", "יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (i y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 7 = ["בעי", "ר\"ל", "המשתחוה", "לדקל", "לולבו", "מהו", "למצוה"] ∧
     (words.drop 7).take 7 = ["באילן", "שנטעו", "מתחלה", "לכך", "לא", "תיבעי", "לך"] ∧
     (words.drop 25).take 8 = ["ואליבא", "דרבי", "יוסי", "בר", "יהודה", "לא", "תיבעי", "לך"]) ∧
    (open111 i y = true ↔ i = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases y <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 18).take 7 = ["כי", "תיבעי", "לך", "באילן", "שנטעו", "ולבסוף", "עבדו"] ∧
     (words.drop 37).take 8 = ["כי", "תיבעי", "לך", "אליבא", "דרבנן", "לענין", "מצוה", "מאי"]) ∧
    (open111 i true ≠ open111 i false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheNarrowedQuestionAboutThePalmBranch
