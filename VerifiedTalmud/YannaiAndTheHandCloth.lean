import VerifiedTalmud.Catalog
/-! 18a:5–6. Measure the joined fabric in half-handbreadths along the limiting dimension. Three handbreadths correspond to six units. On this half-handbreadth grid every positive size counts for holding. Reish Lakish reports Yannai’s weaving example, and the baraita supplies the fig cutters. -/
namespace Talmud.YannaiAndTheHandCloth
open Catalog

def paragraph5 : List String := ["גמ׳", "תנא", "קיצע", "מכולן", "שלשה", "ועשה", "מהן", "בגד", "למשכב", "שלשה", "למושב", "טפח", "לאחיזה", "כל", "שהו"]
def paragraph6 : List String := ["מאי", "לאחיזה", "אמר", "ר\"ל", "אמר", "ר'", "ינאי", "שכן", "עומד", "לנוולה", "במתניתא", "תנא", "הואיל", "וראוי", "לקוצצי", "תאנים"]

def words : List String := paragraph5 ++ paragraph6
abbrev bed (n : Nat) := 6 ≤ n
abbrev seat (n : Nat) := 2 ≤ n
abbrev grip (n : Nat) := 0 < n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yannai» then decide ((words.drop 20).take 2 = ["ר'", "ינאי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 8).take 4 = ["למשכב", "שלשה", "למושב", "טפח"]) ∧
    ((seat n ∧ ¬ bed n) ↔ 2 ≤ n ∧ n < 6) := by
  refine ⟨by decide, ?_⟩
  unfold bed seat
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 12).take 3 = ["לאחיזה", "כל", "שהו"] ∧
     (words.drop 22).take 3 = ["שכן", "עומד", "לנוולה"] ∧
     (words.drop 27).take 4 = ["הואיל", "וראוי", "לקוצצי", "תאנים"]) ∧
    ((grip n ∧ ¬ seat n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold grip seat
  omega

end Talmud.YannaiAndTheHandCloth
