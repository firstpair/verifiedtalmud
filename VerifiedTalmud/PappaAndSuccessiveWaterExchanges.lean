import VerifiedTalmud.Catalog
/-! 22a:12. In a forty-seah pool each exchange can remove at most one seah of the original water. Under a strict original-majority test, the worst-case remaining quantity exceeds half exactly through nineteen exchanges. This does not settle whether equality is permitted. If withdrawals total n and r of this amount comes from later additions, the original amount remaining is bounded below by forty minus n. Before forty exchanges this bound is sharp only when none of the added water was withdrawn. -/
namespace Talmud.PappaAndSuccessiveWaterExchanges
open Catalog

def words : List String := ["אמר", "רב", "פפא", "למעוטי", "נתן", "סאה", "ונטל", "סאה", "דתנן", "מקוה", "שיש", "בו", "מ'", "סאה", "מכוונות", "נתן", "סאה", "ונטל", "סאה", "הרי", "זה", "כשר", "ואמר", "רב", "יהודה", "בר", "שילא", "אמר", "רב", "אסי", "א\"ר", "יוחנן", "עד", "רובו"]

def conservative (n : Nat) := 20 < 40 - n

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 10 = ["מקוה", "שיש", "בו", "מ'", "סאה", "מכוונות", "נתן", "סאה", "ונטל", "סאה"] ∧
     (words.drop 32).take 2 = ["עד", "רובו"]) ∧
    (conservative n ↔ n ≤ 19) := by
  refine ⟨by decide, ?_⟩
  unfold conservative
  omega

theorem consequence (n r : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 7 = ["נתן", "סאה", "ונטל", "סאה", "הרי", "זה", "כשר"] ∧
     (words.drop 22).take 5 = ["ואמר", "רב", "יהודה", "בר", "שילא"]) ∧
    (r ≤ n → n ≤ 40 → 40-n ≤ 40-(n-r) ∧ (40-(n-r) = 40-n ↔ r = 0)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PappaAndSuccessiveWaterExchanges
