import VerifiedTalmud.Catalog
/-! 67b:11–12. Stages are numbered: one, leaving the Temple courtyard; two, leaving the wall of Jerusalem; three, reaching the cliff; four, pushing the goat off. Rabbi Yehuda sets the second stage. With the same numbering, Rabbi Yose sets the third stage and Rabbi Shimon the fourth. Whoever is impure on Rabbi Shimon’s view is impure on the others’ too. -/
namespace Talmud.WhenTheDispatcherIsImpure
open Catalog

def paragraph11 : List String := ["יכול", "משיצא", "חוץ", "לחומת", "עזרה", "ת\"ל", "המשלח", "אי", "המשלח", "יכול", "עד", "שיגיע", "לצוק", "תלמוד", "לומר", "והמשלח", "הא", "כיצד", "משיצא", "חוץ", "לחומת", "ירושלים", "דברי", "ר'", "יהודה"]
def paragraph12 : List String := ["רבי", "יוסי", "אומר", "עזאזל", "וכבס", "עד", "שהגיע", "לצוק", "ר'", "שמעון", "אומר", "(ויקרא", "טז,", "כו)", "והמשלח", "את", "השעיר", "לעזאזל", "יכבס", "בגדיו", "זורקו", "בבת", "ראש", "ומטמא", "בגדים"]

def words : List String := paragraph11 ++ paragraph12
abbrev yehudaStage : Nat := 2
abbrev yoseStage : Nat := 3
abbrev shimonStage : Nat := 4
abbrev garmentsImpure (stageReached threshold : Nat) : Prop := threshold ≤ stageReached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 4 = ["רבי", "יוסי", "אומר", "עזאזל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 4 = ["משיצא", "חוץ", "לחומת", "ירושלים"]) ∧
    (garmentsImpure k yehudaStage ↔ k ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold garmentsImpure yehudaStage
  omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 5 = ["זורקו", "בבת", "ראש", "ומטמא", "בגדים"]) ∧
    (garmentsImpure k shimonStage → garmentsImpure k yoseStage ∧ garmentsImpure k yehudaStage) := by
  refine ⟨by decide, ?_⟩
  unfold garmentsImpure shimonStage yoseStage yehudaStage
  omega

end Talmud.WhenTheDispatcherIsImpure
