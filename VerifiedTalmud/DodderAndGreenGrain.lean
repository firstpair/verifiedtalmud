import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:3–5. The flags mark fully ripened produce and growth from the ground; the blessing “fruit of the ground” needs both. The Rav Yehuda bar Ami at whose door he sat is linked to the catalog entry spelled Rabbi Yehuda bar Ami. Both grow from the ground, so ripeness decides. -/
namespace Talmud.DodderAndGreenGrain
open Catalog

def paragraph3 : List String := ["ר'", "זירא", "כי", "הוה", "חליש", "מגרסיה", "הוה", "אזיל", "ויתיב", "אפיתחא", "דרב", "יהודה", "בר", "אמי", "אמר", "כי", "נפקי", "ועיילי", "רבנן", "איקום", "מקמייהו", "ואקבל", "בהו", "אגרא"]
def paragraph4 : List String := ["נפק", "אתא", "ינוקא", "דבי", "רב", "א\"ל", "מאי", "אגמרך", "רבך", "א\"ל", "כשות", "בורא", "פרי", "האדמה", "חזיז", "שהכל", "נהיה", "בדברו", "אמר", "ליה", "אדרבה", "איפכא", "מיסתברא", "האי", "מארעא", "קא", "מרבי", "והאי", "מאוירא", "קא", "מרבי"]
def paragraph5 : List String := ["והלכתא", "כינוקא", "דבי", "רב", "מ\"ט", "האי", "גמר", "פירי", "והאי", "לאו", "גמר", "פירי", "ומאי", "דקאמרת", "האי", "מארעא", "קא", "רבי", "והאי", "מאוירא", "קא", "רבי", "לא", "היא", "כשות", "נמי", "מארעא", "קא", "רבי", "דהא", "קא", "חזינן", "דקטלינן", "לה", "להיזמתא", "ומייתא", "כשותא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev ofTheGround (ripened fromGround : Bool) := ripened && fromGround

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 4 = ["זירא", "כי", "הוה", "חליש"]) else
  if p = «rabbi-yehudah-b-ami» then decide ((words.drop 10).take 4 = ["דרב", "יהודה", "בר", "אמי"]) else
  false

theorem textualCase (r g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ami» = true ∧
     (words.drop 47).take 8 = ["האי", "מארעא", "קא", "מרבי", "והאי", "מאוירא", "קא", "מרבי"]) ∧
    (ofTheGround r false = false ∧ (ofTheGround true g = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ami» = true ∧
     (words.drop 60).take 7 = ["האי", "גמר", "פירי", "והאי", "לאו", "גמר", "פירי"]) ∧
    (ofTheGround r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DodderAndGreenGrain
