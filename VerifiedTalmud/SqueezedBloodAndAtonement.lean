import VerifiedTalmud.Catalog
/-! 65a:11–12. The flags mark that we follow Rabbi Yehuda and that the blood is squeezed. For him it is proper blood, liable to karet. The flags mark that the blood is squeezed and that it is the blood of life. Only life blood atones, so squeezed blood does not. -/
namespace Talmud.SqueezedBloodAndAtonement
open Catalog

def paragraph11 : List String := ["והלא", "דם", "התמצית", "מעורב", "בו", "רבי", "יהודה", "לטעמיה", "דאמר", "דם", "התמצית", "דם", "מעליא", "הוא", "דתניא", "דם", "התמצית", "באזהרה", "רבי", "יהודה", "אומר", "בהיכרת"]
def paragraph12 : List String := ["והאמר", "ר'", "אלעזר", "מודה", "ר'", "יהודה", "לענין", "כפרה", "שאינו", "מכפר", "שנא'", "(ויקרא", "יז,", "יא)", "כי", "הדם", "הוא", "בנפש", "יכפר"]

def words : List String := paragraph11 ++ paragraph12
abbrev squeezedIsBlood (yehudaView squeezed : Bool) : Bool := yehudaView && squeezed
abbrev atones (squeezed lifeBlood : Bool) : Bool := !squeezed && lifeBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 3 = ["רבי", "יהודה", "לטעמיה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 2 = ["אלעזר", "מודה"]) else
  false

theorem textualCase (y s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 5 = ["דם", "התמצית", "דם", "מעליא", "הוא"]) ∧
    (squeezedIsBlood y s = true ↔ y = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 28).take 4 = ["לענין", "כפרה", "שאינו", "מכפר"]) ∧
    (atones s l = true ↔ s = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.SqueezedBloodAndAtonement
