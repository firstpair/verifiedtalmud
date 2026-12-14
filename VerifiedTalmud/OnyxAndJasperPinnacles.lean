import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 75a:8–9. The first flag marks the leviathan’s skin spread on the walls, the second that its radiance shines from one end of the world to the other. One side says onyx, the other jasper; the pinnacles will be of both, as the word kadkhod suggests. -/
namespace Talmud.OnyxAndJasperPinnacles
open Catalog

def paragraph8 : List String := ["והשאר", "פורסו", "הקב\"ה", "על", "חומות", "ירושלים", "וזיוו", "מבהיק", "מסוף", "העולם", "ועד", "סופו", "שנאמר", "(ישעיהו", "ס,", "ג)", "והלכו", "גוים", "לאורך", "ומלכים", "לנוגה", "זרחך:"]
def paragraph9 : List String := ["(ישעיהו", "נד,", "יב)", "ושמתי", "כדכד", "שמשותיך", "א\"ר", "שמואל", "בר", "נחמני", "פליגי", "תרי", "מלאכי", "ברקיעא", "גבריאל", "ומיכאל", "ואמרי", "לה", "תרי", "אמוראי", "במערבא", "ומאן", "אינון", "יהודה", "וחזקיה", "בני", "רבי", "חייא", "חד", "אמר", "שוהם", "וחד", "אמר", "ישפה", "אמר", "להו", "הקב\"ה", "להוי", "כדין", "וכדין"]

def words : List String := paragraph8 ++ paragraph9
abbrev lightForNations (spreadOnWalls endToEnd : Bool) := spreadOnWalls && endToEnd
abbrev pinnacles (onyx jasper : Bool) := onyx && jasper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 29).take 4 = ["שמואל", "בר", "נחמני", "פליגי"]) else
  if p = «gabriel» then decide ((words.drop 36).take 2 = ["גבריאל", "ומיכאל"]) else
  if p = «michael» then decide ((words.drop 37).take 2 = ["ומיכאל", "ואמרי"]) else
  if p = «yehudah-b-hiyya» then decide ((words.drop 45).take 3 = ["יהודה", "וחזקיה", "בני"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 46).take 3 = ["וחזקיה", "בני", "רבי"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «gabriel» = true ∧
     inPassage «michael» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 6).take 6 = ["וזיוו", "מבהיק", "מסוף", "העולם", "ועד", "סופו"]) ∧
    (lightForNations s e = true ↔ (s = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «gabriel» = true ∧
     inPassage «michael» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 59).take 3 = ["להוי", "כדין", "וכדין"]) ∧
    (pinnacles true true = true ∧ pinnacles true false = false ∧ pinnacles false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnyxAndJasperPinnacles
