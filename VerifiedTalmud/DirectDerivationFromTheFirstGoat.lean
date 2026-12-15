import VerifiedTalmud.Catalog
/-! 10a:7–10. Number the first goat zero. A conclusion may be one inference away from its source and may not be reused as an intermediate premise here. Give each later goat one direct edge from the first. Compare its derivation depth with the chain. -/
namespace Talmud.DirectDerivationFromTheFirstGoat
open Catalog

def paragraph7 : List String := ["ר'", "מאיר", "אומר", "כל", "השעירים", "כפרתן", "שוה", "כו':"]
def paragraph8 : List String := ["אמר", "ר'", "חמא", "בר", "ר'", "חנינא", "מאי", "טעמא", "דר'", "מאיר", "אמר", "קרא", "שעיר", "ושעיר", "הוקשו", "כל", "השעירים", "זה", "לזה", "וי\"ו", "מוסיף", "על", "ענין", "ראשון"]
def paragraph9 : List String := ["קסלקא", "דעתך", "כל", "חד", "וחד", "מחבריה", "גמר", "והאמר", "ר'", "יוחנן", "כל", "התורה", "כולה", "למידין", "למד", "מלמד", "חוץ", "מקדשים", "שאין", "למידין", "למד", "מלמד"]
def paragraph10 : List String := ["הא", "לא", "קשיא", "כולהו", "מקמא", "גמרי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev depth (direct : Bool) (position : Nat) := if direct then min 1 position else position
abbrev permitted (direct : Bool) (position : Nat) := depth direct position ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 9).take 5 = ["ר'", "חמא", "בר", "ר'", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["כל", "השעירים", "כפרתן", "שוה"] ∧
     (words.drop 8).take 6 = ["אמר", "ר'", "חמא", "בר", "ר'", "חנינא"] ∧
     (words.drop 22).take 5 = ["הוקשו", "כל", "השעירים", "זה", "לזה"] ∧
     (words.drop 32).take 7 = ["קסלקא", "דעתך", "כל", "חד", "וחד", "מחבריה", "גמר"] ∧
     (words.drop 48).take 6 = ["חוץ", "מקדשים", "שאין", "למידין", "למד", "מלמד"]) ∧
    (permitted false n ↔ n < 2) := by
  refine ⟨by decide, ?_⟩
  simp [permitted, depth] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 6 = ["הא", "לא", "קשיא", "כולהו", "מקמא", "גמרי"]) ∧
    (permitted true n ∧ (depth true n < depth false n ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [permitted, depth] <;> omega

end Talmud.DirectDerivationFromTheFirstGoat
