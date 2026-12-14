import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 148b:6–7. A dying man who gave all his property and recovered cannot retract, for he may have property elsewhere. Rav Aḥa bar Minyumi is linked to rav-aha-b-rav-minyomi. Flags: he wrote all; he may have property elsewhere. When he says “all my property”, leaving no room for property elsewhere, he can retract; Mar bar Rav Ashi answers that it is known he has none. -/
namespace Talmud.DyingManWhoGaveAllAndRecovered
open Catalog

def paragraph6 : List String := ["אמר", "רב", "אחא", "בר", "מניומי", "אמר", "רב", "נחמן", "שכיב", "מרע", "שכתב", "כל", "נכסיו", "לאחרים", "ועמד", "אינו", "חוזר", "חיישינן", "שמא", "יש", "לו", "נכסים", "במדינה", "אחרת"]
def paragraph7 : List String := ["ואלא", "מתני'", "דקתני", "לא", "שייר", "קרקע", "כל", "שהוא", "אין", "מתנתו", "קיימת", "היכי", "משכחת", "לה", "אמר", "רב", "חמא", "באומר", "כל", "נכסי", "מר", "בר", "רב", "אשי", "אמר", "במוחזק", "לן", "דלית", "ליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev canRetract (wroteAll mayHaveElsewhere : Bool) := wroteAll && !mayHaveElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-minyomi» then decide ((words.drop 0).take 5 = ["אמר", "רב", "אחא", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-hama» then decide ((words.drop 38).take 3 = ["אמר", "רב", "חמא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 44).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-aha-b-rav-minyomi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hama» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 8).take 9 = ["שכיב", "מרע", "שכתב", "כל", "נכסיו", "לאחרים", "ועמד", "אינו", "חוזר"]) ∧
    (canRetract w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-aha-b-rav-minyomi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hama» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 38).take 6 = ["אמר", "רב", "חמא", "באומר", "כל", "נכסי"]) ∧
    (canRetract a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DyingManWhoGaveAllAndRecovered
