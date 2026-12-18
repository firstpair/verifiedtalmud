import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JudahStrip
open Catalog

/- SOURCE: Zevachim 53b:7–9.
MODELING: The tribal names refer to biblical territorial labels. Model Eleazar’s necessary condition on a base at the corner. Its location on Judah’s strip is incompatible with ownership by Benjamin even though the strip enters Benjamin’s surrounding region. -/

def fits (speaker owner : Person) (base : Prop) :=
  speaker=«rabbi-elazar-b-pedat» ∧ (base → owner=«benjamin»)

def attribution8 : List String := ["מ\"ט", "אמר", "ר'", "אלעזר", "לפי", "שלא", "היתה", "בחלקו", "של", "טורף", "דאמר", "רב", "שמואל", "בר", "רב", "יצחק", "מזבח", "אוכל", "בחלקו", "של", "יהודה", "אמה"]
def attribution9 : List String := ["אמר", "רבי", "לוי", "בר", "חמא", "אמר", "רבי", "חמא", "ברבי", "חנינא", "רצועה", "היתה", "יוצאה", "מחלקו", "של", "יהודה", "ונכנסה", "בחלקו", "של", "בנימין", "והיה", "בנימין", "הצדיק", "מצטער", "עליה", "בכל", "יום", "לנוטלה", "שנאמר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution8.drop 11).take 5 = ["רב", "שמואל", "בר", "רב", "יצחק"]) else
  if p = «rabbi-levi-b-hama» then decide ((attribution9.drop 1).take 4 = ["רבי", "לוי", "בר", "חמא"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution9.drop 6).take 4 = ["רבי", "חמא", "ברבי", "חנינא"]) else
  false

theorem excluded (b : Prop) (h : fits «rabbi-elazar-b-pedat» «judah» b) : (participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-levi-b-hama» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (¬b) := by
  refine ⟨by decide, ?_⟩
  have n : «judah» ≠ «benjamin» := by decide
  unfold fits at h
  grind

theorem defeatsFour (a b c d : Prop)
    (h : fits «rabbi-elazar-b-pedat» «judah» d) :
    (participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-levi-b-hama» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (¬(a ∧ b ∧ c ∧ d)) := by
  refine ⟨by decide, ?_⟩
  have e := (excluded d h).2
  grind

theorem necessaryOnly :
    (participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-levi-b-hama» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (fits «rabbi-elazar-b-pedat» «benjamin» True ∧
    fits «rabbi-elazar-b-pedat» «benjamin» False) := by
  refine ⟨by decide, ?_⟩
  simp [fits]

end Talmud.JudahStrip
