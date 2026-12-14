import VerifiedTalmud.Catalog
/-! 107a:6. Those who heard the earlier report thought only kiddush was excluded. The first flag marks kiddush, the second havdala; date beer serves for neither. Rav Ḥisda reports it from Rav; a second report gives it from Shmuel through Rav Taḥlifa bar Avimi, who is not linked because the catalog spells his patronymic differently (bar Avdimi). -/
namespace Talmud.NoHavdalaOverDateBeer
open Catalog

def words : List String := ["סבור", "מינה", "קדושי", "הוא", "דלא", "מקדשינן", "עילויה", "אבל", "אבדולי", "מבדלינן", "אמר", "להו", "רב", "חסדא", "הכי", "אמר", "רב", "כשם", "שאין", "מקדשין", "עליו", "כך", "אין", "מבדילין", "עליו", "איתמר", "נמי", "אמר", "רב", "תחליפא", "בר", "אבימי", "אמר", "שמואל", "כשם", "שאין", "מקדשין", "עליו", "כך", "אין", "מבדילין", "עליו"]

abbrev permittedOver (forKiddush forHavdala : Bool) := !forKiddush && !forHavdala
def ruleSource (secondReport : Bool) : Person := if secondReport then «shmuel-(amora)» else «rav»

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 4 = ["אמר", "להו", "רב", "חסדא"]) else
  if p = «rav» then decide ((words.drop 14).take 3 = ["הכי", "אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 32).take 3 = ["אמר", "שמואל", "כשם"]) else
  false

theorem textualCase (h k : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 8 = ["כשם", "שאין", "מקדשין", "עליו", "כך", "אין", "מבדילין", "עליו"]) ∧
    (permittedOver true h = false ∧ permittedOver k true = false ∧ permittedOver false false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases k <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 7 = ["אמר", "רב", "תחליפא", "בר", "אבימי", "אמר", "שמואל"]) ∧
    (ruleSource false = «rav» ∧ ruleSource true = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoHavdalaOverDateBeer
