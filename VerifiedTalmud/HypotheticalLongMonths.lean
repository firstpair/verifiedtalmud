import VerifiedTalmud.Catalog

namespace Talmud.HypotheticalLongMonths
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 3:1:4.
MODELING: Distinguish reports of nonoccurrence from hypothetical clauses. The consequents are placeholders since the argument concerns conditional form alone. -/

def reports (p : Person) (nisanLong : Prop) := p=rabi ∧ ¬nisanLong

def autumn (p : Person) (tishriLong : Prop) := p=rav ∧ ¬tishriLong

def rules (nisanLong : Prop) (tishriLong : Prop) (nRule : Prop) (tRule : Prop) := (nisanLong → nRule) ∧ (tishriLong → tRule)

theorem noOccurrenceRequired (nisanLong : Prop) (tishriLong : Prop) : reports rabi nisanLong → autumn rav tishriLong → rules nisanLong tishriLong False False := by
  unfold reports autumn rules at *
  grind

theorem recoveringHistoricalContent (nisanLong : Prop) (tishriLong : Prop) : (∀ a b, rules nisanLong tishriLong a b) ↔ reports rabi nisanLong ∧ autumn rav tishriLong := by
  unfold rules reports autumn
  constructor
  · intro h; specialize h False False; grind
  · grind

end Talmud.HypotheticalLongMonths
