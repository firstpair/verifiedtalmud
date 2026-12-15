import VerifiedTalmud.Catalog
/-! 63a:16–17. Each listed sensation counts once: yawning, sneezing, pain at the stomach, pain in the lower abdomen and a discharge, five in all. A continuous discharge is a sign only where it marks the onset; Ulla son of Rav Ilai gives the answer, whose content continues in the next paragraph. The catalog entry rav-ulla-b-rav-ilai is used (a second entry ulla-b-rav-ilai has the same Hebrew). -/
namespace Talmud.DischargeAsASignOfTheCycle
open Catalog

def paragraph16 : List String := ["כדקתני", "אלו", "הן", "וסתות", "היתה", "מפהקת", "מעטשת", "וחוששת", "בפי", "כריסה", "ובשפולי", "מעיה", "ושופעת"]
def paragraph17 : List String := ["שופעת", "הא", "שפעה", "ואזלא", "אמר", "עולא", "בריה", "דרב", "עלאי"]

def words : List String := paragraph16 ++ paragraph17
abbrev listed (yawn sneeze stomach abdomen discharge : Nat) : Nat := yawn + sneeze + stomach + abdomen + discharge
abbrev signal (continuous onset : Bool) : Bool := !continuous || onset
abbrev resolver : Person := «rav-ulla-b-rav-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rav-ulla-b-rav-ilai» then decide ((words.drop 18).take 4 = ["עולא", "בריה", "דרב", "עלאי"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «rav-ulla-b-rav-ilai» = true ∧
     (words.drop 4).take 9 = ["היתה", "מפהקת", "מעטשת", "וחוששת", "בפי", "כריסה", "ובשפולי", "מעיה", "ושופעת"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → listed a b c d e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  omega

theorem consequence  :
    (inPassage «rav-ulla-b-rav-ilai» = true ∧
     (words.drop 17).take 5 = ["אמר", "עולא", "בריה", "דרב", "עלאי"]) ∧
    (resolver = «rav-ulla-b-rav-ilai» ∧ signal true true = true ∧ signal true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DischargeAsASignOfTheCycle
