import VerifiedTalmud.Catalog
/-! 118b:9–11. Rav Yehuda bar Yishmael objects from the pomegranate tip, in contrast with its blossom. The further objection adduces the hide and congealed broth. A seed-only rule misses both classes. Number the three extensions in order, for seed, trees and animal foods. The excluded blossom remains outside. Index three is necessary even after including the fruit tip. -/
namespace Talmud.ThreeFamiliesOfProtectiveCoverings
open Catalog

def paragraph9 : List String := ["ואמאי", "קרי", "כאן", "על", "כל", "זרע", "זרוע", "וליכא"]
def paragraph10 : List String := ["ותו", "הא", "דתנן", "העור", "והרוטב", "והקיפה", "וכו'", "מצטרף", "לטמא", "טומאת", "אוכלים", "מנלן"]
def paragraph11 : List String := ["אלא", "תלתא", "קראי", "כתיבי", "(ויקרא", "יא,", "לז)", "על", "כל", "זרע", "זרוע", "אשר", "יזרע", "חד", "לשומר", "דזרעים", "וחד", "לשומר", "דאילנות", "אידך", "לשומר", "בשר", "וביצים", "ודגים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
def context118bp8 : List String := ["מתקיף", "לה", "רב", "יהודה", "בר", "ישמעאל", "הא", "דתנן", "הפיטמא", "של", "רמון", "מצטרפת", "והנץ", "שלו", "אין", "מצטרף"]
inductive Case where
  | grain | fruitTip | blossom | hide | broth | shell | fish
  deriving DecidableEq
def useOf : Case → Nat
  | .grain => 1
  | .fruitTip => 2
  | .blossom => 0
  | _ => 3
def counted (limit : Nat) (c : Case) := 0 < useOf c ∧ useOf c ≤ limit
def inPassage (p : Person) : Bool :=
  if p = «rebbi-yudan-b-rebbi-ismael» then decide ((context118bp8.drop 2).take 4 = ["רב", "יהודה", "בר", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yudan-b-rebbi-ismael» = true ∧
     (words.drop 0).take 8 = ["ואמאי", "קרי", "כאן", "על", "כל", "זרע", "זרוע", "וליכא"] ∧
     (words.drop 11).take 9 = ["העור", "והרוטב", "והקיפה", "וכו'", "מצטרף", "לטמא", "טומאת", "אוכלים", "מנלן"]) ∧
    (((context118bp8.drop 8).take 8 = ["הפיטמא", "של", "רמון", "מצטרפת", "והנץ", "שלו", "אין", "מצטרף"]) ∧ (counted 1 .grain ∧ ¬ counted 1 .fruitTip ∧ ¬ counted 1 .hide ∧ ¬ counted 1 .broth)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold counted
  decide

theorem consequence (c : Case) (n : Nat) :
    ((words.drop 21).take 3 = ["תלתא", "קראי", "כתיבי"] ∧
     (words.drop 27).take 6 = ["על", "כל", "זרע", "זרוע", "אשר", "יזרע"] ∧
     (words.drop 33).take 11 = ["חד", "לשומר", "דזרעים", "וחד", "לשומר", "דאילנות", "אידך", "לשומר", "בשר", "וביצים", "ודגים"]) ∧
    (((context118bp8.drop 8).take 8 = ["הפיטמא", "של", "רמון", "מצטרפת", "והנץ", "שלו", "אין", "מצטרף"]) ∧ ((counted 3 c ↔ c ≠ .blossom) ∧ (counted n .shell ↔ 3 ≤ n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · cases c <;> unfold counted <;> decide
  · simp [counted, useOf]

end Talmud.ThreeFamiliesOfProtectiveCoverings
