import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13a:1–2. The text gives Rav Aḥlai and, as an alternative tradition, Rav Yeḥiel. A true flag would mean the assignment was recorded. The text says it was not determined. -/
namespace Talmud.AhlaiOrYehielBetween
open Catalog

def paragraph1 : List String := ["ר\"ע", "אומר", "על", "זה", "ועל", "זה", "נחלקו", "כו':"]
def paragraph2 : List String := ["ר\"ע", "היינו", "תנא", "קמא", "איכא", "בינייהו", "דרב", "אחלי", "ואיתימא", "רב", "יחיאל", "ולא", "מסיימי"]

def words : List String := paragraph1 ++ paragraph2
abbrev attributed (alternate : Bool) : Person := if alternate then «rav-yehiel» else «rav-ahlai»
abbrev sideKnown (recorded : Bool) := recorded

def inPassage (p : Person) : Bool :=
  if p = «rav-ahlai» then decide ((words.drop 15).take 1 = ["אחלי"]) else
  if p = «rav-yehiel» then decide ((words.drop 18).take 1 = ["יחיאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-ahlai» = true ∧
     inPassage «rav-yehiel» = true ∧
     (words.drop 12).take 7 = ["איכא", "בינייהו", "דרב", "אחלי", "ואיתימא", "רב", "יחיאל"]) ∧
    (attributed false = «rav-ahlai» ∧ attributed true = «rav-yehiel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-ahlai» = true ∧
     inPassage «rav-yehiel» = true ∧
     (words.drop 19).take 2 = ["ולא", "מסיימי"]) ∧
    (sideKnown r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AhlaiOrYehielBetween
