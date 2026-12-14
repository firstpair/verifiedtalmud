import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:9–10. Slaves are like land for both; the first flag marks the baraita that also requires land that does not move. Slaves move, so under it the buyer does not acquire the movable property. The verse pairs the gifts with fortified cities, land that does not move. -/
namespace Talmud.SlavesLikeLandThatDoesNotMove
open Catalog

def paragraph9 : List String := ["אמר", "רב", "איקא", "בריה", "דרב", "אמי", "דכ\"ע", "עבדים", "כמקרקעי", "דמי", "והדתניא", "קנה", "שפיר", "והדתניא", "לא", "קנה", "בעינן", "קרקע", "דומיא", "דערים", "מצורות", "ביהודה", "דלא", "ניידי"]
def paragraph10 : List String := ["דתנן", "נכסים", "שאין", "להם", "אחריות", "נקנין", "עם", "נכסים", "שיש", "להם", "אחריות", "בכסף", "בשטר", "ובחזקה", "מנהני", "מילי", "אמר", "חזקיה", "דאמר", "קרא", "(דברי", "הימים", "ב", "כא,", "ג)", "ויתן", "להם", "אביהם", "מתנות", "רבות", "לכסף", "ולזהב", "ולמגדנות", "עם", "ערי", "מצורות", "ביהודה"]

def words : List String := paragraph9 ++ paragraph10
abbrev acquiresMovables (needsImmobile likeLand immobile : Bool) := likeLand && (!needsImmobile || immobile)

def inPassage (p : Person) : Bool :=
  if p = «rav-ika-b-rav-ami» then decide ((words.drop 1).take 5 = ["רב", "איקא", "בריה", "דרב", "אמי"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 41).take 1 = ["חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «rav-ika-b-rav-ami» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 6).take 7 = ["דכ\"ע", "עבדים", "כמקרקעי", "דמי", "והדתניא", "קנה", "שפיר"]) ∧
    (acquiresMovables false true false = true ∧ acquiresMovables true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-ika-b-rav-ami» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 57).take 4 = ["עם", "ערי", "מצורות", "ביהודה"]) ∧
    (acquiresMovables n true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SlavesLikeLandThatDoesNotMove
