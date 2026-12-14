import VerifiedTalmud.Catalog
/-! 41a:10–11. One who boiled and then roasted, or roasted and then boiled, is liable; the first flag marks boiling, the second roasting afterwards. The Gemara asks, since it is already roasted by fire; liability rests on the boiling. -/
namespace Talmud.BoiledThenRoastedPaschalLamb
open Catalog

def paragraph10 : List String := ["ורבנן", "האי", "בשל", "מבושל", "מאי", "עבדי", "להו", "מבעי", "ליה", "לכדתניא", "בשלו", "ואח\"כ", "צלאו", "או", "שצלאו", "ואח\"כ", "בשלו", "חייב"]
def paragraph11 : List String := ["בשלמא", "בשלו", "ואח\"כ", "צלאו", "חייב", "דהא", "בשליה", "אלא", "צלאו", "ואח\"כ", "בשלו", "הא", "צלי", "אש", "הוא", "אמאי"]

def words : List String := paragraph10 ++ paragraph11
abbrev liableBoiled (boiled roastedAfter : Bool) := boiled

theorem textualCase (r : Bool) :
    ((words.drop 10).take 8 = ["בשלו", "ואח\"כ", "צלאו", "או", "שצלאו", "ואח\"כ", "בשלו", "חייב"]) ∧
    (liableBoiled true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 29).take 5 = ["הא", "צלי", "אש", "הוא", "אמאי"]) ∧
    (liableBoiled false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BoiledThenRoastedPaschalLamb
