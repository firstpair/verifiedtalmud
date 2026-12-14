import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 94a:6–7. The first flag is acceptance of that teaching, which includes adults and all the more minors. The first tanna does not accept the teaching and ben Nanas does. -/
namespace Talmud.AbayeTheEldersOrphans
open Catalog

def paragraph6 : List String := ["אביי", "אמר", "דאביי", "קשישא", "איכא", "בינייהו", "דתני", "אביי", "קשישא", "יתומים", "שאמרו", "גדולים", "ואין", "צ\"ל", "קטנים"]
def paragraph7 : List String := ["ת\"ק", "לית", "ליה", "דאביי", "קשישא", "ובן", "ננס", "אית", "ליה", "דאביי", "קשישא"]

def words : List String := paragraph6 ++ paragraph7
abbrev oathNeeded (acceptsRule orphansMinor : Bool) := acceptsRule || orphansMinor

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «abaye-the-elder» then decide ((words.drop 7).take 2 = ["אביי", "קשישא"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 20).take 2 = ["ובן", "ננס"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abaye-the-elder» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 9).take 4 = ["יתומים", "שאמרו", "גדולים", "ואין"]) ∧
    (oathNeeded true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «abaye-the-elder» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 16).take 10 = ["לית", "ליה", "דאביי", "קשישא", "ובן", "ננס", "אית", "ליה", "דאביי", "קשישא"]) ∧
    (oathNeeded false false = false ∧ oathNeeded true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeTheEldersOrphans
