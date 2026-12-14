import VerifiedTalmud.Catalog
/-! 25a:17–18. The number names the acquirer: 2 for the one who hoed, 0 for no one. One who scattered turnip seed does not acquire, and another who then hoed a little acquires it. The first flag marks sowing, the second hoeing. At the moment he sowed the land was not improved; the improvement came of itself afterwards, whereas hoeing improves the land at once. -/
namespace Talmud.SowingOnAConvertsLand
open Catalog

def paragraph17 : List String := ["למאי", "אי", "לנכסי", "הגר", "היינו", "דירמיה", "ביראה", "דאמר", "ירמיה", "ביראה", "אמר", "רב", "יהודה", "האי", "מאן", "דשדא", "ליפתא", "אפילא", "דארעא", "דגר", "ואתא", "ישראל", "אחרינא", "רפק", "בה", "פורתא", "בתרא", "קני", "קמא", "לא", "קני"]
def paragraph18 : List String := ["מ\"ט", "בעידנא", "דשדא", "לא", "קא", "שבח", "כי", "קא", "שבחא", "ממילא", "קא", "משבחא"]

def words : List String := paragraph17 ++ paragraph18
abbrev acquirer (_firstSowed laterHoed : Bool) : Nat := if laterHoed then 2 else 0
abbrev improvesAtOnce (sowing hoeing : Bool) := hoeing && !sowing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 26).take 5 = ["בתרא", "קני", "קמא", "לא", "קני"]) ∧
    (acquirer true true = 2 ∧ acquirer true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 32).take 5 = ["בעידנא", "דשדא", "לא", "קא", "שבח"]) ∧
    (improvesAtOnce false true = true ∧ improvesAtOnce true false = false ∧ improvesAtOnce s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SowingOnAConvertsLand
