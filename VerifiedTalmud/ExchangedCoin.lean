import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExchangedCoin
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:8:7.
MODELING: Distinguish Rabban Simeon's tithe requirement from Yose's proposed inference to financial responsibility for lost exchange money. Do not treat the latter as a formal consequence without a bridge. -/

def report (p : Person) (exchanged : Prop) (tithe : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (exchanged → tithe)

def inference (loss : Prop) (responsible : Prop) := loss → responsible

def attribution7 : List String := ["תַּנִּי", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "אִם", "הֶחֱלִיף", "אֶת", "הַמָּעָה", "צָרִיךְ", "לְעַשֵּׂר.", "אָמַר", "רִבִּי", "יוֹסֵי", "הָדָא", "אָמְרָה", "הַנּוֹתֵן", "מָעוֹת", "לַחֲבֵירוֹ", "לְהַחֲלִיפָן", "וְאָבְדוּ", "חַיָיב", "בְּאַחֵרָיוּתָן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 12).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  false

theorem independentQuestion (exchanged : Prop) (tithe : Prop) (loss : Prop) : (participant «rabbi-yose-b-zevida» = true) ∧
    (report «rabban-shimon-b-gamliel-(ii)» exchanged tithe → exchanged → loss → tithe ∧ inference loss True ∧ ¬inference loss False) := by
  refine ⟨by decide, ?_⟩
  unfold report inference at *
  grind

theorem requiredBridge (exchanged : Prop) (tithe : Prop) (loss : Prop) (responsible : Prop) : (participant «rabbi-yose-b-zevida» = true) ∧
    (report «rabban-shimon-b-gamliel-(ii)» exchanged tithe → exchanged → (tithe ∧ loss → responsible) → inference loss responsible) := by
  refine ⟨by decide, ?_⟩
  unfold report inference at *
  grind

end Talmud.ExchangedCoin
