import VerifiedTalmud.Catalog
/-! 9a:19–21. The mishna lists fifteen; Levi asked Rabbi (Rabbi Yehuda HaNasi) why it does not list sixteen. Levi is levi-b-sisi, Rabbi’s student. The first flag marks a case belonging to this chapter, the second that it is disputed. Her status is a dispute between Rabbi Yehuda and the Rabbis, and the mishna lists only undisputed cases. -/
namespace Talmud.FifteenWivesNotSixteen
open Catalog

def paragraph19 : List String := ["א\"ל", "לוי", "לרבי", "מאי", "איריא", "דתני", "ט\"ו", "ליתני", "ט\"ז", "א\"ל", "כמדומה", "לי", "שאין", "לו", "מוח", "בקדקדו"]
def paragraph20 : List String := ["מאי", "דעתך", "אמו", "אנוסת", "אביו"]
def paragraph21 : List String := ["אמו", "אנוסת", "אביו", "פלוגתא", "דרבי", "יהודה", "ורבנן", "היא", "ובפלוגתא", "לא", "קא", "מיירי"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev listed : Nat := 15
abbrev included (inThisChapter disputed : Bool) : Bool := inThisChapter && !disputed

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 1).take 2 = ["לוי", "לרבי"]) else
  if p = «rabi» then decide ((words.drop 2).take 2 = ["לרבי", "מאי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 4 = ["דתני", "ט\"ו", "ליתני", "ט\"ז"]) ∧
    (listed = 15 ∧ listed + 1 = 16) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c d : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 24).take 9 = ["פלוגתא", "דרבי", "יהודה", "ורבנן", "היא", "ובפלוגתא", "לא", "קא", "מיירי"]) ∧
    (included c d = true ↔ (c = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.FifteenWivesNotSixteen
