import VerifiedTalmud.Catalog
/-! 45a:20–22. Count the bulls offered. The flag says whether there are libations for all of them. Rabbi Shimon reads the equal ephah as this rule, since bulls and rams have different measures. -/
namespace Talmud.OneBullWithLibations
open Catalog

def paragraph20 : List String := ["א\"ר", "שמעון", "אם", "היו", "להם", "פרים", "מרובין", "[וכו']:"]
def paragraph21 : List String := ["ת\"ר", "(יחזקאל", "מו,", "ז)", "ואיפה", "לפר", "ואיפה", "לאיל", "יעשה", "מנחה", "ולכבשים", "כאשר", "תשיג", "ידו", "ושמן", "הין", "לאיפה", "א\"ר", "שמעון", "וכי", "מדת", "פרים", "ואילים", "אחת", "היא"]
def paragraph22 : List String := ["אלא", "שאם", "היו", "להם", "פרים", "מרובין", "ולא", "היו", "נסכים", "יביאו", "פר", "אחד", "ונסכיו", "ואל", "יקרבו", "כולן", "בלא", "נסכים", "ואם", "היו", "להם"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev offered2220 (bulls : Nat) (libationsForAll : Bool) : Nat := if libationsForAll then bulls else min bulls 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["א\"ר", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 9 = ["יביאו", "פר", "אחד", "ונסכיו", "ואל", "יקרבו", "כולן", "בלא", "נסכים"]) ∧
    (offered2220 7 false = 1 ∧ offered2220 7 true = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 6 = ["וכי", "מדת", "פרים", "ואילים", "אחת", "היא"]) ∧
    (offered2220 13 false = 1 ∧ offered2220 1 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneBullWithLibations
