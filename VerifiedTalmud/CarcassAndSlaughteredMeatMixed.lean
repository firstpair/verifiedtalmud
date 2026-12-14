import VerifiedTalmud.Catalog
/-! 23b:1–3. He follows appearance, so the two are one kind, and for him a kind mixed with its own kind is not nullified. For the Rabbis a kind with its own kind is nullified, which Rabbi Ḥiyya would not need to state; for Rabbi Yehuda it is not nullified at all. -/
namespace Talmud.CarcassAndSlaughteredMeatMixed
open Catalog

def paragraph1 : List String := ["רבי", "יהודה", "בתר", "חזותא", "אזיל", "ואידי", "ואידי", "מין", "במינו", "הוא"]
def paragraph2 : List String := ["אלא", "אליבא", "דרבי", "חייא", "דתני", "רבי", "חייא", "נבילה", "ושחוטה", "בטילות", "זו", "בזו"]
def paragraph3 : List String := ["רבי", "חייא", "אליבא", "דמאן", "אי", "אליבא", "דרבנן", "הא", "אמרי", "עולין", "הוא", "דלא", "מבטלי", "אהדדי", "הא", "מין", "במינו", "בטיל", "ואי", "אליבא", "דר'", "יהודה", "כל", "מין", "במינו", "לר'", "יהודה", "לא", "בטיל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev nullified (sameKind yehudaView : Bool) : Bool := !(sameKind && yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["יהודה", "בתר", "חזותא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 14).take 3 = ["דתני", "רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 8 = ["בתר", "חזותא", "אזיל", "ואידי", "ואידי", "מין", "במינו", "הוא"]) ∧
    (nullified true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 44).take 7 = ["כל", "מין", "במינו", "לר'", "יהודה", "לא", "בטיל"]) ∧
    (nullified true false = true ∧ nullified true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassAndSlaughteredMeatMixed
