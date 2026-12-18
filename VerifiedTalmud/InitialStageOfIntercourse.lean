import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 55b:15–17. Stages are numbered 1 for external contact (a kiss), 2 for insertion of the corona and 3 for complete intercourse. Rabbi Yoḥanan calls everything from the kiss to the insertion of the corona the initial stage. Complete intercourse is literal completion, stage 3, which therefore never coincides with the initial stage. -/
namespace Talmud.InitialStageOfIntercourse
open Catalog

def paragraph15 : List String := ["כי", "אתא", "רבין", "א\"ר", "יוחנן", "העראה", "זו", "הכנסת", "עטרה", "אדרבה", "בר", "בר", "חנה", "ודאי", "פליג", "אדשמואל", "מי", "לימא", "פליג"]
def paragraph16 : List String := ["לא", "מנשיקה", "ועד", "הכנסת", "עטרה", "העראה", "קרי", "לה"]
def paragraph17 : List String := ["כי", "אתא", "רב", "שמואל", "בר", "יהודה", "א\"ר", "יוחנן", "העראה", "זו", "הכנסת", "עטרה", "גמר", "ביאה", "גמר", "ביאה", "ממש"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev isInitial (stage : Nat) : Prop := 1 ≤ stage ∧ stage ≤ 2
abbrev isComplete (stage : Nat) : Prop := stage = 3

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 29).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((paragraph15.drop 9).take 4 = ["אדרבה", "בר", "בר", "חנה"]) else
  if p = «shmuel-(amora)» then decide ((paragraph15.drop 15).take 1 = ["אדשמואל"]) else
  false

theorem textualCase (s : Nat) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 20).take 7 = ["מנשיקה", "ועד", "הכנסת", "עטרה", "העראה", "קרי", "לה"]) ∧
    (isInitial s ↔ s = 1 ∨ s = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold isInitial
  omega

theorem consequence (s : Nat) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 39).take 5 = ["גמר", "ביאה", "גמר", "ביאה", "ממש"]) ∧
    (¬ (isInitial s ∧ isComplete s))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold isInitial isComplete
  omega

end Talmud.InitialStageOfIntercourse
