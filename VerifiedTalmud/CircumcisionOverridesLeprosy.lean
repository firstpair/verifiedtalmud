import VerifiedTalmud.Catalog
/-! 132b:9–10. A positive command overrides a mere prohibition, but not a prohibition joined to a positive command. Kinds: 0 an adult, 1 one in between, 2 an eight-day infant. “Flesh” is written for the adult and the infant; the Gemara asks about the one in between. -/
namespace Talmud.CircumcisionOverridesLeprosy
open Catalog

def paragraph9 : List String := ["לישנא", "אחרינא", "מילה", "דוחה", "את", "הצרעת", "מ\"ט", "דאתי", "עשה", "ודחי", "לא", "תעשה", "ומאי", "או", "אינו", "דקאמר", "הדר", "קאמר", "אימר", "דאמרינן", "דאתי", "עשה", "ודחי", "את", "לא", "תעשה", "לא", "תעשה", "גרידא", "האי", "עשה", "ולא", "תעשה", "הוא", "ומה", "אני", "מקיים", "ימול", "בשר", "ערלתו", "בזמן", "שאין", "בה", "בהרת", "ת\"ל", "בשר", "ואע\"פ", "שיש", "שם", "בהרת"]
def paragraph10 : List String := ["תינח", "גדול", "דכתיב", "בהו", "בשר", "קטן", "נמי", "כתיב", "ביה", "בשר", "בינוני", "מנלן"]

def words : List String := paragraph9 ++ paragraph10
abbrev overrides (positive negativeOnly : Bool) : Bool := positive && negativeOnly
abbrev fleshWritten (kind : Nat) : Bool := decide (kind ≠ 1)

theorem textualCase  :
    ((words.drop 7).take 5 = ["דאתי", "עשה", "ודחי", "לא", "תעשה"]) ∧
    (overrides true true = true ∧ overrides true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 50).take 12 = ["תינח", "גדול", "דכתיב", "בהו", "בשר", "קטן", "נמי", "כתיב", "ביה", "בשר", "בינוני", "מנלן"]) ∧
    (fleshWritten 0 = true ∧ fleshWritten 2 = true ∧ fleshWritten 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisionOverridesLeprosy
