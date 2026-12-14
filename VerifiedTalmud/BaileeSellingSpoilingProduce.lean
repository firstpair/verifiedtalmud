import VerifiedTalmud.Catalog
/-! 38a:11–12. The flags record whether excess spoilage arises at once and whether the bailee sold early. On his view excess spoilage is rare and comes later, after the owner has already separated tithes, so no one eats untithed produce. The same definition. Excess spoilage is common and arises at once, so an early sale risks the owner separating tithes from produce already sold. -/
namespace Talmud.BaileeSellingSpoilingProduce
open Catalog

def paragraph11 : List String := ["ולרב", "נחמן", "בר", "יצחק", "נמי", "נזבנינהו", "לכהנים", "בדמי", "תרומה", "בהא", "פליגי", "דרבה", "בר", "בר", "חנה", "סבר", "יותר", "מכדי", "חסרונן", "לא", "שכיח", "מידי", "וכי", "משתכח", "לקמיה", "הוא", "דהויא", "יתר", "מכדי", "חסרונן", "אי", "עביד", "להו", "בעה\"ב", "תרומה", "ומעשר", "על", "מקום", "אחר", "מקמיה", "דהוו", "להו", "יותר", "מכדי", "חסרונן", "עביד", "להו", "הלכך", "כי", "הוו", "להו", "יותר", "מכדי", "חסרונן", "נזבנינהו", "לכהנים", "בדמי", "תרומה"]
def paragraph12 : List String := ["ורב", "נחמן", "בר", "יצחק", "סבר", "יתר", "מכדי", "חסרונן", "משכח", "שכיח", "וכי", "הוו", "להו", "לאלתר", "הוא", "דהוו", "להו", "ואי", "אמרת", "נזבנינהו", "זימנין", "דקדים", "ומזבין", "להו", "וכי", "עביד", "להו", "בעל", "הבית", "תרומה", "ומעשר", "על", "מקום", "אחר", "לא", "ידע", "דזבנא", "וקא", "אכיל", "טבלים"]

def words : List String := paragraph11 ++ paragraph12
abbrev riskOfTevel (excessArisesAtOnce soldEarly : Bool) := excessArisesAtOnce && soldEarly

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 11).take 4 = ["דרבה", "בר", "בר", "חנה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 58).take 4 = ["ורב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 22).take 8 = ["וכי", "משתכח", "לקמיה", "הוא", "דהויא", "יתר", "מכדי", "חסרונן"]) ∧
    (riskOfTevel false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 68).take 7 = ["וכי", "הוו", "להו", "לאלתר", "הוא", "דהוו", "להו"]) ∧
    (riskOfTevel true s = s ∧ (riskOfTevel x s = true ↔ x = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases s <;> decide

end Talmud.BaileeSellingSpoilingProduce
