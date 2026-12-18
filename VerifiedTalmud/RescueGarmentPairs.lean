import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RescueGarmentPairs
open Catalog

/- SOURCE: Shabbat 120a:8.
MODELING: Count entries in Rabbi Yose's eighteen garments by individual garments rather than sets. The list explicitly pairs four items and closes with three single items. Treat the size of the initial single group as unknown to check the parsing. Do not decide how many trips are allowed. -/

def inventory (p : Person) (singles : Nat) (pairs : Nat) := p=«rabbi-yose-b-chalafta» ∧ singles+2*pairs+3=18

def attribution8 : List String := ["ת\"ר", "לובש", "מוציא", "ופושט", "וחוזר", "ולובש", "ומוציא", "ופושט", "ואפילו", "כל", "היום", "כולו", "דברי", "רבי", "מאיר", "רבי", "יוסי", "אומר", "שמנה", "עשר", "כלים", "ואלו", "הם", "שמנה", "עשר", "כלים", "מקטורן", "אונקלי", "ופונדא", "קלבוס", "של", "פשתן", "וחלוק", "ואפיליות", "ומעפורת", "ושני", "ספרקין", "ושני", "מנעלים", "ושני", "אנפילאות", "וב'", "פרגד", "וחגור", "שבמתניו", "וכובע", "שבראשו", "וסודר", "שבצוארו:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution8.drop 13).take 2 = ["רבי", "מאיר"]) else
  false

theorem initialListSize (singles : Nat) (pairs : Nat) : (participant «rabbi-meir» = true) ∧
    (inventory «rabbi-yose-b-chalafta» singles pairs → pairs=4 → singles=7) := by
  refine ⟨by decide, ?_⟩
  unfold inventory at *
  grind

theorem countingSetsInstead (singles : Nat) (pairs : Nat) (missing : Nat) : (participant «rabbi-meir» = true) ∧
    (inventory «rabbi-yose-b-chalafta» singles pairs → (singles+pairs+3+missing=18 ↔ missing=pairs)) := by
  refine ⟨by decide, ?_⟩
  unfold inventory at *
  grind

end Talmud.RescueGarmentPairs
