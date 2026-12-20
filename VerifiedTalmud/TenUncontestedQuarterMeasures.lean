import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:8, 38a:9. In Rabbi Elazar’s list and Rav Kahana’s mnemonic, both groups of remaining liquids belong to the same Sabbath heading. With four prior white cases and five red ones, compute how many headings remain. The response excludes disputed cases. The same filter is used next for Rabbi Yehuda’s amount of water. Apply it as a test for these proposed additions only. -/
namespace Talmud.TenUncontestedQuarterMeasures
open Catalog

def paragraph8 : List String := ["בשבת", "דתנן", "ושאר", "כל", "המשקין", "ברביעית", "ושאר", "כל", "השופכים", "ברביעית"]
def paragraph9 : List String := ["ותו", "ליכא", "והאיכא", "מרביעית", "נוטלין", "לידים", "לאחד", "ואפילו", "לשנים", "בפלוגתא", "לא", "קא", "מיירי"]
def context38ap4 : List String := ["א\"ר", "אלעזר", "עשר", "רביעיות", "הן", "ונקיט", "רב", "כהנא", "בידיה", "חמש", "סומקתא", "וחמש", "חיוורתא", "חמש", "סומקתא", "נזיר", "ועושה", "פסח", "שהורו", "במקדש", "ומתו"]
def context38ap10 : List String := ["והא", "איכא", "היה", "מביא", "פיילי", "של", "חרס", "ונותן", "לתוכה", "חצי", "לוג", "מים", "מן", "הכיור", "ור'", "יהודה", "אומר", "רביעית", "בפלוגתא", "לא", "קא", "מיירי"]
def words : List String := paragraph8 ++ paragraph9

def listed (quarter disputed : Bool) := quarter && !disputed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context38ap4.drop 1).take 4 = ["אלעזר", "עשר", "רביעיות", "הן"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context38ap4.drop 6).take 3 = ["רב", "כהנא", "בידיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context38ap10.drop 15).take 7 = ["יהודה", "אומר", "רביעית", "בפלוגתא", "לא", "קא", "מיירי"]) else
  false

theorem twoSubclasses (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (context38ap4.drop 9).take 4 = ["חמש", "סומקתא", "וחמש", "חיוורתא"] ∧
     (words.drop 2).take 8 = ["ושאר", "כל", "המשקין", "ברביעית", "ושאר", "כל", "השופכים", "ברביעית"]) ∧
    (5 + (4+n) = 10 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem disputed (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["מרביעית", "נוטלין", "לידים", "לאחד", "ואפילו", "לשנים"] ∧
     (words.drop 19).take 4 = ["בפלוגתא", "לא", "קא", "מיירי"]) ∧
    (listed true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TenUncontestedQuarterMeasures
