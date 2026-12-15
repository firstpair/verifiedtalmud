import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34a:18–19. The flags mark that the fire broke out by itself and that no one misused the wood. Then no one is liable for misuse, so the ash never becomes non-sacred; the forbidden ash of the baraita is this case. The flags mark that the ash is from the daily removal of the ashes and that it is consecrated. Such ash is forbidden forever. -/
namespace Talmud.AshesOfBurnedConsecratedWood
open Catalog

def paragraph18 : List String := ["אמר", "רמי", "בר", "חמא", "כגון", "דנפלה", "דליקה", "בעצי", "הקדש", "מאליה", "כיון", "דלא", "ידיע", "מאן", "דלא", "הוי", "איניש", "דלמעול", "דליפוק", "אפרן", "לחולין"]
def paragraph19 : List String := ["רב", "שמעיה", "אמר", "כי", "תניא", "הא", "מתניתא", "בתרומת", "הדשן", "תניא", "דלעולם", "אסור"]

def words : List String := paragraph18 ++ paragraph19
abbrev ashPermitted (fireByItself noTrespasser : Bool) : Bool := fireByItself && noTrespasser
abbrev ashForbiddenForever (altarAshRemoval consecrated : Bool) : Bool := altarAshRemoval && consecrated

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-shemaya» then decide ((words.drop 21).take 2 = ["רב", "שמעיה"]) else
  false

theorem textualCase (f n : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-shemaya» = true ∧
     (words.drop 4).take 6 = ["כגון", "דנפלה", "דליקה", "בעצי", "הקדש", "מאליה"]) ∧
    (ashPermitted f n = false ↔ f = false ∨ n = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence (a c : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-shemaya» = true ∧
     (words.drop 28).take 5 = ["בתרומת", "הדשן", "תניא", "דלעולם", "אסור"]) ∧
    (ashForbiddenForever a c = true ↔ a = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.AshesOfBurnedConsecratedWood
