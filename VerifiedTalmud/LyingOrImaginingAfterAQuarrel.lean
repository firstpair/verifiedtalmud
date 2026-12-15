import VerifiedTalmud.Catalog
/-! 116a:10–11. She says he divorced her before named witnesses, and they deny it ever happened. The first flag says she named the witnesses, the second that they denied it. Rav Ḥanina says she lies; Rav Shimi bar Ashi says she reports what she imagines. The first flag is lying, the second imagining; either reason rejects her report of his death. Plain רב חנינא is not identified with any catalog Ḥanina, so he is left unnamed. -/
namespace Talmud.LyingOrImaginingAfterAQuarrel
open Catalog

def paragraph10 : List String := ["באומרת", "גירשתני", "בפני", "פלוני", "ופלוני", "ושאילנא", "ואמרו", "לא", "היו", "דברים", "מעולם"]
def paragraph11 : List String := ["מ\"ט", "דקטטה", "רב", "חנינא", "אמר", "משום", "דמשקרא", "רב", "שימי", "בר", "אשי", "אמר", "משום", "דאמרה", "בדדמי", "מאי", "בינייהו"]

def words : List String := paragraph10 ++ paragraph11
abbrev quarrel (namedWitnesses witnessesDeny : Bool) : Bool := namedWitnesses && witnessesDeny
abbrev rejected (lies imagines : Bool) : Bool := lies || imagines

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 18).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 0).take 11 = ["באומרת", "גירשתני", "בפני", "פלוני", "ופלוני", "ושאילנא", "ואמרו", "לא", "היו", "דברים", "מעולם"]) ∧
    (quarrel true true = true ∧ quarrel n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (l i : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 18).take 8 = ["רב", "שימי", "בר", "אשי", "אמר", "משום", "דאמרה", "בדדמי"]) ∧
    (rejected true i = true ∧ rejected l true = true ∧ rejected false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.LyingOrImaginingAfterAQuarrel
