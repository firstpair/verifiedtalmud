import VerifiedTalmud.Catalog
/-! 83a:9–11. Read the attribution as Shmuel reporting Rabbi Eliezer and death as death at the hand of Heaven. The leftover offering is presented as a challenge. Model the consequence conditionally. -/
namespace Talmud.TwoSourcesForDesecration
open Catalog

def paragraph9 : List String := ["האוכל", "את", "הטבל", "מנלן", "דאמר", "שמואל", "משום", "ר\"א", "מניין", "לאוכל", "את", "הטבל", "שהוא", "במיתה", "דכתיב", "(ויקרא", "כב,", "טו)", "ולא", "יחללו", "את", "קדשי", "בני", "ישראל", "[את]", "אשר", "ירימו", "לה'", "בעתידים", "לתרום", "הכתוב", "מדבר"]
def paragraph10 : List String := ["ויליף", "חילול", "חילול", "מתרומה", "מה", "להלן", "במיתה", "אף", "כאן", "במיתה"]
def paragraph11 : List String := ["ונילוף", "חילול", "חילול", "מנותר", "מה", "להלן", "בכרת", "אף", "כאן", "בכרת"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Penalty where | death | karet deriving DecidableEq
abbrev analogy (teruma : Bool) := if teruma then Penalty.death else Penalty.karet

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 4 = ["דאמר", "שמואל", "משום", "ר\"א"] ∧
     (words.drop 28).take 4 = ["בעתידים", "לתרום", "הכתוב", "מדבר"] ∧
     (words.drop 32).take 10 = ["ויליף", "חילול", "חילול", "מתרומה", "מה", "להלן", "במיתה", "אף", "כאן", "במיתה"]) ∧
    (analogy true = Penalty.death) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 42).take 10 = ["ונילוף", "חילול", "חילול", "מנותר", "מה", "להלן", "בכרת", "אף", "כאן", "בכרת"]) ∧
    (analogy t = Penalty.karet ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoSourcesForDesecration
