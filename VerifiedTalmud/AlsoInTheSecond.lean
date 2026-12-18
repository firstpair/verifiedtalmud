import VerifiedTalmud.Catalog
/-! 12b:1–2. In his second year; temples are numbered 1 and 2. Likewise on the Ninth of Av. -/
namespace Talmud.AlsoInTheSecond
open Catalog

def paragraph1 : List String := ["שניה", "עלה", "וכיבש", "יהויקים:"]
def paragraph2 : List String := ["וכן", "בשניה"]

def words : List String := paragraph1 ++ paragraph2
abbrev ninthOfAv2603 (temple : Nat) : Bool := temple == 1 || temple == 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["שניה", "עלה", "וכיבש", "יהויקים:"]) ∧
    (ninthOfAv2603 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["וכן", "בשניה"]) ∧
    (ninthOfAv2603 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlsoInTheSecond
