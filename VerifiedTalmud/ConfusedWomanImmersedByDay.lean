import VerifiedTalmud.Catalog
/-! 69a:11–12. The flags mark that Ravin reports and that Rabbi Yosei, son of Rabbi Ḥanina, objects from the case of a confused woman. The report contains both. The flags mark that it is night and that it is her first week. In the first week she is immersed only at night, not by day. -/
namespace Talmud.ConfusedWomanImmersedByDay
open Catalog

def paragraph11 : List String := ["איני", "והא", "כי", "אתא", "רבין", "אמר", "מתיב", "ר'", "יוסי", "ברבי", "חנינא", "טועה"]
def paragraph12 : List String := ["ולא", "ידענא", "מאי", "תיובתיה", "דקי\"ל", "שבוע", "קמא", "דאתיא", "לקמן", "בלילותא", "מטבלינן", "לה", "ביממא", "לא", "מטבלינן", "לה"]

def words : List String := paragraph11 ++ paragraph12
abbrev objectionCited (ravinReports yoseObjects : Bool) : Bool := ravinReports && yoseObjects
abbrev immersedAt (night firstWeek : Bool) : Bool := night || !firstWeek

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 4).take 1 = ["רבין"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 8).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (r y : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 8).take 4 = ["יוסי", "ברבי", "חנינא", "טועה"]) ∧
    (objectionCited r y = true ↔ r = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases y <;> decide

theorem consequence (n f : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 21).take 7 = ["בלילותא", "מטבלינן", "לה", "ביממא", "לא", "מטבלינן", "לה"]) ∧
    (immersedAt n f = false ↔ n = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> decide

end Talmud.ConfusedWomanImmersedByDay
