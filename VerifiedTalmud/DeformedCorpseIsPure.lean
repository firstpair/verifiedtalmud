import VerifiedTalmud.Catalog
/-! 27b:15–16. The first flag marks a corpse whose form is intact, the second a shared roof. Without an intact form it does not impart impurity under the roof. The first flag marks a skeleton that remains intact, the second a burned corpse. A burned corpse with its skeleton intact is impure. -/
namespace Talmud.DeformedCorpseIsPure
open Catalog

def paragraph15 : List String := ["ריש", "לקיש", "אמר", "שפיר", "שטרפוהו", "במימיו", "נעשה", "כמת", "שנתבלבלה", "צורתו"]
def paragraph16 : List String := ["אמר", "ליה", "רבי", "יוחנן", "לריש", "לקיש", "מת", "שנתבלבלה", "צורתו", "מנלן", "דטהור", "אילימא", "מהא", "דאמר", "רבי", "שבתאי", "אמר", "ר'", "יצחק", "מגדלאה", "ואמרי", "לה", "א\"ר", "יצחק", "מגדלאה", "א\"ר", "שבתאי", "מת", "שנשרף", "ושלדו", "קיימת", "טמא", "מעשה", "היה", "וטמאו", "לו", "פתחים", "גדולים"]

def words : List String := paragraph15 ++ paragraph16
abbrev imparts (formIntact underRoof : Bool) := formIntact && underRoof
abbrev burnedImpure (skeletonIntact burned : Bool) := skeletonIntact || !burned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["ריש", "לקיש", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 4 = ["אמר", "ליה", "רבי", "יוחנן"]) else
  if p = «rebbi-sabbatai» then decide ((words.drop 23).take 3 = ["דאמר", "רבי", "שבתאי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-sabbatai» = true ∧
     (words.drop 3).take 7 = ["שפיר", "שטרפוהו", "במימיו", "נעשה", "כמת", "שנתבלבלה", "צורתו"]) ∧
    (imparts false r = false ∧ imparts true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-sabbatai» = true ∧
     (words.drop 37).take 5 = ["מת", "שנשרף", "ושלדו", "קיימת", "טמא"]) ∧
    (burnedImpure true b = true ∧ burnedImpure false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DeformedCorpseIsPure
