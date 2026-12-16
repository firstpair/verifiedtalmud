import VerifiedTalmud.Catalog
/-! 8b:1–2. The baraita links judgment on Rosh HaShana to the earthly declaration. Numbers order events, without measuring elapsed days. The condition supplies precedence alone. Two distinct later positions satisfy it. -/
namespace Talmud.TheTwoCourtsAndTheNewMonth
open Catalog

def paragraph1 : List String := ["שהחדש", "מתכסה", "בו", "הוי", "אומר", "זה", "ר\"ה", "וכתיב", "(תהלים", "פא,", "ה)", "כי", "חק", "לישראל", "הוא", "משפט", "לאלהי", "יעקב"]
def paragraph2 : List String := ["ת\"ר", "כי", "חק", "לישראל", "הוא", "משפט", "לאלהי", "יעקב", "מלמד", "שאין", "ב\"ד", "של", "מעלה", "נכנסין", "לדין", "אא\"כ", "קידשו", "ב\"ד", "של", "מטה", "את", "החדש"]

def words : List String := paragraph1 ++ paragraph2
abbrev order281 (sanctified assembled : Nat) := sanctified < assembled

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 17).take 1 = ["יעקב"]) else
  false

theorem textualCase (s a : Nat) :
    (inPassage «jacob» = true ∧
     (words.drop 0).take 7 = ["שהחדש", "מתכסה", "בו", "הוי", "אומר", "זה", "ר\"ה"] ∧
     (words.drop 11).take 7 = ["כי", "חק", "לישראל", "הוא", "משפט", "לאלהי", "יעקב"] ∧
     (words.drop 26).take 14 = ["מלמד", "שאין", "ב\"ד", "של", "מעלה", "נכנסין", "לדין", "אא\"כ", "קידשו", "ב\"ד", "של", "מטה", "את", "החדש"]) ∧
    (order281 s a → ¬ a ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold order281
  omega

theorem consequence (s : Nat) :
    (inPassage «jacob» = true ∧
     (words.drop 27).take 13 = ["שאין", "ב\"ד", "של", "מעלה", "נכנסין", "לדין", "אא\"כ", "קידשו", "ב\"ד", "של", "מטה", "את", "החדש"]) ∧
    (order281 s (s+1) ∧ order281 s (s+2)) := by
  refine ⟨by decide, ?_⟩
  unfold order281
  omega

end Talmud.TheTwoCourtsAndTheNewMonth
