import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32a:5. Use 1 is drinking and use 2 deriving benefit. He testified that it was drunk in Akko, but the Sages did not concede. The names of the one who drank and of his son are abbreviated and not linked. -/
namespace Talmud.WineInGentileJugs
open Catalog

def words : List String := ["מיתיבי", "הדרדורין", "והרוקבאות", "של", "עובדי", "כוכבים", "יין", "של", "ישראל", "כנוס", "בהן", "אסור", "בשתיה", "ומותר", "בהנאה", "העיד", "שמעון", "בן", "גודא", "לפני", "בנו", "של", "ר\"ג", "על", "ר\"ג", "ששתה", "ממנו", "בעכו", "ולא", "הודו", "לו"]

abbrev allowedUse (use : Nat) (conceded : Bool) := if use = 2 then true else conceded

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-guda» then decide ((words.drop 16).take 3 = ["שמעון", "בן", "גודא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-guda» = true ∧
     (words.drop 11).take 4 = ["אסור", "בשתיה", "ומותר", "בהנאה"]) ∧
    (allowedUse 1 false = false ∧ allowedUse 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «shimon-b-guda» = true ∧
     (words.drop 15).take 4 = ["העיד", "שמעון", "בן", "גודא"] ∧
     (words.drop 25).take 6 = ["ששתה", "ממנו", "בעכו", "ולא", "הודו", "לו"]) ∧
    (allowedUse 1 c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WineInGentileJugs
