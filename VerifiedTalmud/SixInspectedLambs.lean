import VerifiedTalmud.Catalog
/-! 13a:9, 13a:10–11. Count just the three kinds in this clause. The first two have lower bounds while the cymbal stands alone. The Sabbath with two festival days serves as a three-day mnemonic for two daily offerings. Any additional offering would exceed that inventory. -/
namespace Talmud.SixInspectedLambs
open Catalog

def paragraph9 : List String := ["מתני׳", "אין", "פוחתין", "מששה", "טלאים", "המבוקרין", "בלשכת", "הטלאים", "כדי", "לשבת", "ולימים", "טובים", "של", "ראש", "השנה", "ומוסיפין", "עד", "עולם", "אין", "פוחתין", "משתי", "חצוצרות", "מתשעה", "כנורות", "ומוסיפין", "עד", "עולם", "והצלצל", "לבד:"]
def paragraph10 : List String := ["גמ׳", "תמידין", "ומוספין", "טובא", "הוו"]
def paragraph11 : List String := ["תנא", "בעלמא", "קאי", "ואתמידין", "לחודיה", "קאי", "ומאי", "כדי", "לשבת", "ולימים", "טובים", "סימנא", "בעלמא", "וה\"ק", "אין", "פוחתין", "מששה", "טלאים"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11

def ensemble (trumpets lyres cymbal : Nat) := 2 ≤ trumpets ∧ 9 ≤ lyres ∧ cymbal = 1
def stock (days additional : Nat) := days * 2 + additional

theorem players (t l c : Nat) :
    ((words.drop 18).take 6 = ["אין", "פוחתין", "משתי", "חצוצרות", "מתשעה", "כנורות"] ∧
     (words.drop 27).take 2 = ["והצלצל", "לבד:"]) ∧
    (ensemble 2 9 1 ∧ (ensemble t l c → 12 ≤ t+l+c)) := by
  refine ⟨by decide, ?_⟩
  unfold ensemble
  omega

theorem lambs (extras : Nat) :
    ((words.drop 30).take 4 = ["תמידין", "ומוספין", "טובא", "הוו"] ∧
     (words.drop 37).take 3 = ["ואתמידין", "לחודיה", "קאי"] ∧
     (words.drop 45).take 2 = ["סימנא", "בעלמא"]) ∧
    (stock 3 0 = 6 ∧ (stock 3 extras ≤ 6 ↔ extras = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold stock
  omega

end Talmud.SixInspectedLambs
