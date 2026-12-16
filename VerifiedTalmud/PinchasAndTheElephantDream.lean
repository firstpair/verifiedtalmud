import VerifiedTalmud.Catalog
/-! 56b:20–21. The reported interpretation moves from singular wonder to wonders of wonders. Use the distinction continued on 57a between a saddled and unsaddled elephant. The model compares only Pinchas and the elephant in the reported interpretations. -/
namespace Talmud.PinchasAndTheElephantDream
open Catalog

def paragraph20 : List String := ["הרואה", "פינחס", "בחלום", "פלא", "נעשה", "לו", "הרואה", "פיל", "בחלום", "פלאות", "נעשו", "לו", "פילים", "פלאי", "פלאות", "נעשו", "לו"]
def paragraph21 : List String := ["והתניא", "כל", "מיני", "חיות", "יפין", "לחלום", "חוץ", "מן", "הפיל", "ומן", "הקוף", "לא", "קשיא"]

def words : List String := paragraph20 ++ paragraph21
abbrev miracle137 := (paragraph20.drop 3).take 3
abbrev wonders137 := paragraph20.drop 13
abbrev favorable137 (elephant saddle : Bool) := !elephant || saddle

def inPassage (p : Person) : Bool :=
  if p = «pinchas» then decide ((words.drop 1).take 1 = ["פינחס"]) else
  false

theorem textualCase  :
    (inPassage «pinchas» = true ∧
     (words.drop 0).take 6 = ["הרואה", "פינחס", "בחלום", "פלא", "נעשה", "לו"] ∧
     (words.drop 12).take 5 = ["פילים", "פלאי", "פלאות", "נעשו", "לו"]) ∧
    (miracle137 = ["פלא","נעשה","לו"] ∧ wonders137 = ["פלאי","פלאות","נעשו","לו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «pinchas» = true ∧
     (words.drop 6).take 6 = ["הרואה", "פיל", "בחלום", "פלאות", "נעשו", "לו"] ∧
     (words.drop 23).take 7 = ["חוץ", "מן", "הפיל", "ומן", "הקוף", "לא", "קשיא"]) ∧
    (favorable137 true s = s ∧ favorable137 false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PinchasAndTheElephantDream
