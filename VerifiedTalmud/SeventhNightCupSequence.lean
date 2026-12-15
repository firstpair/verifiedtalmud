import VerifiedTalmud.Catalog
/-! 102b:4–5. Expand the four initials as wine, kiddush, light and havdala. The inference to Passover is supplied by the passage. Check the missing blessing in the enumerated order. -/
namespace Talmud.SeventhNightCupSequence
open Catalog

def paragraph4 : List String := ["והא", "יו\"ט", "שחל", "להיות", "אחר", "השבת", "דאית", "ליה", "ואמר", "רב", "יקנ\"ה"]
def paragraph5 : List String := ["אמרי", "מדלא", "אמר", "זמן", "מכלל", "דבשביעי", "של", "פסח", "עסקינן", "דכל", "מאי", "דהוה", "ליה", "אכיל", "ליה", "ולית", "לי'"]

def words : List String := paragraph4 ++ paragraph5
inductive Rite where | wine | sanctify | flame | separate | time deriving DecidableEq
open Rite
abbrev rites := [wine, sanctify, flame, separate]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["ואמר", "רב", "יקנ\"ה"]) ∧
    (rites.drop 1 = [sanctify, flame, separate]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 12).take 8 = ["מדלא", "אמר", "זמן", "מכלל", "דבשביעי", "של", "פסח", "עסקינן"]) ∧
    (time ∉ rites) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeventhNightCupSequence
