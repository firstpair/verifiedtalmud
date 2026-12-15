import VerifiedTalmud.Catalog
/-! 19b:1–2. Use Hanina’s examples and one sela. Model complete unavailability as the limiting case of scarcity. Use Yohanan’s Tiberias example. Count whole sela available for this illustrative purchase. -/
namespace Talmud.AQuotedPriceWithoutAccessToGrain
open Catalog

def paragraph1 : List String := ["בצורתא", "מדינתא", "אמדינתא", "כפנא", "וא\"ר", "חנינא", "סאה", "בסלע", "ושכיחא", "בצורתא", "ארבעה", "ולא", "שכיחא", "כפנא"]
def paragraph2 : List String := ["א\"ר", "יוחנן", "לא", "שנו", "אלא", "בזמן", "שהמעות", "בזול", "ופירות", "ביוקר", "אבל", "מעות", "ביוקר", "ופירות", "בזול", "מתריעין", "עליה", "מיד", "דא\"ר", "יוחנן", "נהירנא", "כד", "הוו", "קיימי", "ד'", "סאין", "בסלע", "והוו", "נפישי", "נפיחי", "כפן", "בטבריא", "מדלית", "איסר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev obtainable (units coins : Nat) (stock : Bool) := if stock then units * coins else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 5).take 1 = ["חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 8 = ["סאה", "בסלע", "ושכיחא", "בצורתא", "ארבעה", "ולא", "שכיחא", "כפנא"]) ∧
    (obtainable 1 1 true = 1 ∧ obtainable 4 1 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 8 = ["אבל", "מעות", "ביוקר", "ופירות", "בזול", "מתריעין", "עליה", "מיד"] ∧
     (words.drop 46).take 2 = ["מדלית", "איסר:"]) ∧
    (obtainable 4 c true = 0 ↔ c = 0) := by
  refine ⟨by decide, ?_⟩
  simp [obtainable] <;> omega

end Talmud.AQuotedPriceWithoutAccessToGrain
