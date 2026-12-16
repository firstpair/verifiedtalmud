import VerifiedTalmud.Catalog
/-! 46a:7. Use a shared fine unit of volume. The apparent conflict concerns positive amounts strictly below an olive-bulk. Assume an olive-bulk has positive volume. Any remnant reaching that measure also passes the positive-remnant test. -/
namespace Talmud.TwoLiverRemnantReadings
open Catalog

def words : List String := ["ניטלה", "הכבד", "וכו':", "הא", "נשתייר", "הימנה", "כלום", "כשרה", "אע\"ג", "דלא", "הוי", "כזית", "והתנן", "ניטל", "הכבד", "ונשתייר", "הימנה", "כזית", "כשרה"]

abbrev any163 (amount : Nat) := 0 < amount
abbrev olive163 (amount unit : Nat) := unit ≤ amount

theorem textualCase (a u : Nat) :
    ((words.drop 3).take 9 = ["הא", "נשתייר", "הימנה", "כלום", "כשרה", "אע\"ג", "דלא", "הוי", "כזית"] ∧
     (words.drop 12).take 7 = ["והתנן", "ניטל", "הכבד", "ונשתייר", "הימנה", "כזית", "כשרה"]) ∧
    ((any163 a ∧ ¬ olive163 a u) ↔ 0 < a ∧ a < u) := by
  refine ⟨by decide, ?_⟩
  unfold any163 olive163
  omega

theorem consequence (u a : Nat) :
    ((words.drop 15).take 4 = ["ונשתייר", "הימנה", "כזית", "כשרה"]) ∧
    (0 < u → olive163 a u → any163 a) := by
  refine ⟨by decide, ?_⟩
  unfold olive163 any163
  omega

end Talmud.TwoLiverRemnantReadings
