import VerifiedTalmud.Catalog
/-! 18b:14–15. Drinks: 0 brine or fish sauce, 1 vinegar, 2 an ordinary drink. The latter clause exempts brine and implies liability for vinegar, which is Rebbi’s view. Vinegar counts as reviving only on Rebbi’s view. -/
namespace Talmud.VinegarRevivesTheSpirit
open Catalog

def paragraph14 : List String := ["והא", "מדסיפא", "רבי", "היא", "דקתני", "שתה", "ציר", "או", "מורייס", "פטור", "הא", "חומץ", "חייב"]
def paragraph15 : List String := ["ומני", "רבי", "היא", "דתניא", "חומץ", "אין", "משיב", "את", "הנפש", "רבי", "אומר", "אומר", "אני", "חומץ", "משיב", "את", "הנפש", "ומדסיפא", "רבי", "רישא", "נמי", "רבי", "אמרי", "סיפא", "רבי", "רישא", "רבנן"]

def words : List String := paragraph14 ++ paragraph15
abbrev revives (drink : Nat) (rebbi : Bool) : Bool := drink == 2 || (drink == 1 && rebbi)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 22).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 8 = ["שתה", "ציר", "או", "מורייס", "פטור", "הא", "חומץ", "חייב"]) ∧
    (revives 0 true = false ∧ revives 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 24).take 6 = ["אומר", "אני", "חומץ", "משיב", "את", "הנפש"]) ∧
    (revives 1 r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.VinegarRevivesTheSpirit
