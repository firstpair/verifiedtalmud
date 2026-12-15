import VerifiedTalmud.Catalog
/-! 72b:1–2. The first flag marks a rite whose slaughter already overrode Shabbat, as with burning the fats; the second a rite that would be unfit at another time. The burning overrides Shabbat whatever the second flag says. No labor precedes the reaping on Shabbat, so for Rabbi Elazar son of Rabbi Shimon it overrides Shabbat only if it would be unfit at another time. -/
namespace Talmud.SlaughterAlreadyOverrodeShabbat
open Catalog

def paragraph1 : List String := ["ורבי", "אלעזר", "בר'", "שמעון", "לא", "שמיע", "ליה"]
def paragraph2 : List String := ["אלא", "שאני", "התם", "שהרי", "דחתה", "שחיטה", "את", "השבת"]

def words : List String := paragraph1 ++ paragraph2
abbrev shabbatOverride (priorLabor unfitLater : Bool) : Bool := priorLabor || unfitLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 1).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 4).take 3 = ["לא", "שמיע", "ליה"]) ∧
    (shabbatOverride true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 10).take 5 = ["שהרי", "דחתה", "שחיטה", "את", "השבת"]) ∧
    (shabbatOverride false true = true ∧ shabbatOverride false false = false ∧ shabbatOverride true x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SlaughterAlreadyOverrodeShabbat
