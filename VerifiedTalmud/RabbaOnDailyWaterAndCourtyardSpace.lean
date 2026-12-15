import VerifiedTalmud.Catalog
/-! 88a:19–20. The edition gives a four-by-four courtyard. In a rectangular layout satisfying the shape requirement we count square cubits. Twelve from the yard need at least four more. He estimates ordinary daily use at two se’a. With that rate fixed, the cumulative estimate increases by two per day. -/
namespace Talmud.RabbaOnDailyWaterAndCourtyardSpace
open Catalog

def paragraph19 : List String := ["החצר", "והאכסדרה", "מצטרפין", "לארבע", "אמות", "וכן", "שתי", "דיוטאות", "זו", "כנגד", "זו", "מקצתן", "עשו", "עוקה", "ומקצתן", "לא", "עשו", "עוקה", "את", "שעשו", "עוקה", "מותרין", "את", "שלא", "עשו", "עוקה", "אסורין:"]
def paragraph20 : List String := ["גמ׳", "מ\"ט", "אמר", "רבה", "מפני", "שאדם", "עשוי", "להסתפק", "סאתים", "מים", "בכל", "יום", "בארבע", "אמות", "אדם", "רוצה", "לזלפן"]

def words : List String := paragraph19 ++ paragraph20
abbrev sufficient (yard porch : Nat) := decide (16 ≤ yard + porch)
abbrev water (days : Nat) := 2 * days

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 30).take 1 = ["רבה"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 5 = ["החצר", "והאכסדרה", "מצטרפין", "לארבע", "אמות"]) ∧
    (sufficient 12 p = true ↔ 4 ≤ p) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient]; omega

theorem consequence (d : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 29).take 10 = ["אמר", "רבה", "מפני", "שאדם", "עשוי", "להסתפק", "סאתים", "מים", "בכל", "יום"]) ∧
    (water (d+1) = water d + 2) := by
  refine ⟨by decide, ?_⟩
  unfold water; omega

end Talmud.RabbaOnDailyWaterAndCourtyardSpace
