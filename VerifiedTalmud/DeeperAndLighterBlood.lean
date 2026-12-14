import VerifiedTalmud.Catalog
/-! 20a:14–16. Version 1 is stated in the name of Rabbi Ami bar Abba, who has no catalog entry: everything is impure except black that is lighter. Version 2 is Rami bar Abba’s: everything is pure except black that is deeper. For him deeper is impure and lighter pure, except the shade of diluted wine, which is pure either way. He declared both samples pure, and Rabbi Ḥanina praised him. -/
namespace Talmud.DeeperAndLighterBlood
open Catalog

def paragraph14 : List String := ["רבי", "אמי", "בר", "אבא", "אמר", "וכולן", "עמוק", "מכן", "טמא", "דיהה", "מכן", "נמי", "טמא", "חוץ", "משחור", "אלא", "מאי", "אהני", "שיעוריה", "דרבנן", "לאפוקי", "דיהה", "דדיהה"]
def paragraph15 : List String := ["ואיכא", "דאמרי", "רמי", "בר", "אבא", "אמר", "וכולן", "עמוק", "מכן", "טהור", "דיהה", "מכן", "טהור", "חוץ", "משחור", "ולהכי", "מהני", "שיעוריה", "דרבנן"]
def paragraph16 : List String := ["בר", "קפרא", "אמר", "וכולן", "עמוק", "מכן", "טמא", "דיהה", "מכן", "טהור", "חוץ", "ממזג", "שעמוק", "מכן", "טהור", "דיהה", "מכן", "טהור", "בר", "קפרא", "אדיהו", "ליה", "ודכי", "אעמיקו", "ליה", "ודכי", "אמר", "רבי", "חנינא", "כמה", "נפיש", "גברא", "דלביה", "כמשמעתיה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev impureBy (version : Nat) (black deeper : Bool) : Bool := if version == 1 then deeper || !black else black && deeper
abbrev kapparaImpure (dilutedWine deeper : Bool) := deeper && !dilutedWine

def inPassage (p : Person) : Bool :=
  if p = «rami-b-abba» then decide ((words.drop 25).take 4 = ["רמי", "בר", "אבא", "אמר"]) else
  if p = «bar-kappara» then decide ((words.drop 42).take 4 = ["בר", "קפרא", "אמר", "וכולן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 68).take 5 = ["אמר", "רבי", "חנינא", "כמה", "נפיש"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-abba» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 9 = ["עמוק", "מכן", "טמא", "דיהה", "מכן", "נמי", "טמא", "חוץ", "משחור"] ∧
     (words.drop 30).take 8 = ["עמוק", "מכן", "טהור", "דיהה", "מכן", "טהור", "חוץ", "משחור"]) ∧
    (impureBy 1 false false = true ∧ impureBy 1 true false = false ∧ impureBy 1 true true = true ∧ impureBy 2 false true = false ∧ impureBy 2 true true = true ∧ impureBy 2 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rami-b-abba» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 52).take 8 = ["חוץ", "ממזג", "שעמוק", "מכן", "טהור", "דיהה", "מכן", "טהור"]) ∧
    (kapparaImpure true d = false ∧ kapparaImpure false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeeperAndLighterBlood
