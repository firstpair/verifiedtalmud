import VerifiedTalmud.Catalog
/-! 49a:1–2. The value 1 stands for the husband and 2 for his heirs. The appraised value goes to the husband, or to his heirs if he is gone. If she was a freed maidservant or a convert married to a convert who left no heirs, no one is entitled and he is exempt. The flags mark a husband or heirs and the ownerless case. -/
namespace Talmud.OffspringPaidToTheHusband
open Catalog

def paragraph1 : List String := ["א\"כ", "משהאשה", "יולדת", "משבחת", "אלא", "שמין", "את", "הולדות", "כמה", "הן", "יפין", "ונותן", "לבעל", "ואם", "אין", "לה", "בעל", "נותן", "ליורשיו"]
def paragraph2 : List String := ["היתה", "שפחה", "ונשתחררה", "או", "גיורת", "פטור:"]

def words : List String := paragraph1 ++ paragraph2
abbrev paidTo (husbandAlive : Bool) : Nat := if husbandAlive then 1 else 2
abbrev liableForOffspring (husbandOrHeirs ownerless : Bool) := husbandOrHeirs && !ownerless

theorem textualCase (h : Bool) :
    ((words.drop 11).take 8 = ["ונותן", "לבעל", "ואם", "אין", "לה", "בעל", "נותן", "ליורשיו"]) ∧
    (paidTo h + (if h then 1 else 0) = 2) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (o : Bool) :
    ((words.drop 19).take 5 = ["היתה", "שפחה", "ונשתחררה", "או", "גיורת"]) ∧
    (liableForOffspring true o = !o ∧ liableForOffspring false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OffspringPaidToTheHusband
