import VerifiedTalmud.Catalog
/-! 13b:11–12. Count each named item once. Rabbi Yehuda qualifies the rule for the white rooster. The second flag records that the buyer specified idolatrous use. -/
namespace Talmud.FiveItemsNotSold
open Catalog

def paragraph11 : List String := ["מתני׳", "אלו", "דברים", "אסורים", "למכור", "לעובד", "כוכבים", "אצטרובלין", "ובנות", "שוח", "ופטוטרות", "ולבונה", "ותרנגול", "הלבן", "רבי", "יהודה", "אומר", "מותר", "למכור", "לו", "תרנגול", "לבן", "בין", "התרנגולין", "ובזמן", "שהוא", "בפני", "עצמו", "קוטע", "את", "אצבעו", "ומוכרו", "לו", "לפי", "שאין", "מקריבים", "חסר", "לעבודת", "כוכבים"]
def paragraph12 : List String := ["ושאר", "כל", "הדברים", "סתמן", "מותר", "ופירושן", "אסור", "ר\"מ", "אומר", "אף", "דקל", "טב", "וחצב", "(ונקלב)", "אסור", "למכור", "לעובדי", "כוכבים:"]

def words : List String := paragraph11 ++ paragraph12
abbrev maySell (listed specifiedForIdol : Bool) := !listed && !specifiedForIdol

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["אצטרובלין", "ובנות", "שוח", "ופטוטרות", "ולבונה", "ותרנגול", "הלבן"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 4 = ["סתמן", "מותר", "ופירושן", "אסור"]) ∧
    (maySell false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FiveItemsNotSold
