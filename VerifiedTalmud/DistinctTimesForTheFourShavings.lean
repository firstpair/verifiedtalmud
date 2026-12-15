import VerifiedTalmud.Catalog
/-! 61a:1–2. Use strict order around a shared reference event, separately for immersion and sprinkling. Partition the four by primary purpose. Compare the all-commandment reading with a mixed reading without deciding Rami’s question. -/
namespace Talmud.DistinctTimesForTheFourShavings
open Catalog

def paragraph1 : List String := ["תני", "רבי", "חייא", "זה", "לפני", "ביאת", "מים", "(חיים)", "וזה", "לאחר", "ביאת", "מים", "זה", "לפני", "זריקת", "דמים", "וזה", "לאחר", "זריקת", "דמים:"]
def paragraph2 : List String := ["שתגלחת", "הנגע", "וכו':", "בעי", "רמי", "בר", "חמא", "הני", "ארבע", "תגלחיות", "דקאמר", "משום", "מצוה", "או", "משום", "אעבורי", "שיער", "טומאה"]

def words : List String := paragraph1 ++ paragraph2
abbrev straddles (beforeTime rite afterTime : Nat) := beforeTime < rite ∧ rite < afterTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["רבי", "חייא"]) else
  if p = «rami-b-hama» then decide ((words.drop 24).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (a r b : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 12 = ["תני", "רבי", "חייא", "זה", "לפני", "ביאת", "מים", "(חיים)", "וזה", "לאחר", "ביאת", "מים"] ∧
     (words.drop 12).take 8 = ["זה", "לפני", "זריקת", "דמים", "וזה", "לאחר", "זריקת", "דמים:"]) ∧
    (straddles a r b → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  unfold straddles; omega

theorem consequence (c h : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 23).take 15 = ["בעי", "רמי", "בר", "חמא", "הני", "ארבע", "תגלחיות", "דקאמר", "משום", "מצוה", "או", "משום", "אעבורי", "שיער", "טומאה"]) ∧
    (c + h = 4 → (c = 4 ↔ h = 0) ∧ (c < 4 ↔ h > 0)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DistinctTimesForTheFourShavings
