import VerifiedTalmud.Catalog
/-! 33b:3. The second flag marks the master. A human king sits inside while his people guard him. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. His servants sit inside and He guards them, as the verse about the keeper says. -/
namespace Talmud.TheKeeperStandsOutside
open Catalog

def words : List String := ["אמר", "רבי", "חנינא", "בוא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "מלך", "יושב", "מבפנים", "ועם", "משמרין", "אותו", "מבחוץ", "מדת", "הקב\"ה", "אינו", "כן", "עבדיו", "יושבין", "מבפנים", "והוא", "משמרן", "מבחוץ", "שנאמר", "(תהלים", "קכא,", "ה)", "ה'", "שומרך", "ה'", "צלך", "על", "יד", "ימינך"]

abbrev guardsOutside (humanWay isMaster : Bool) := humanWay != isMaster

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "חנינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 14).take 7 = ["מלך", "יושב", "מבפנים", "ועם", "משמרין", "אותו", "מבחוץ"]) ∧
    (guardsOutside true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 25).take 6 = ["עבדיו", "יושבין", "מבפנים", "והוא", "משמרן", "מבחוץ"]) ∧
    (guardsOutside false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheKeeperStandsOutside
