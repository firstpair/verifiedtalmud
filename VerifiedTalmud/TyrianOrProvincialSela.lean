import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:11–12. Amounts are in half-zuz: a Tyrian sela is four zuz, a provincial sela an eighth of it, and a maneh a hundred zuz, the amount Rabbi Yehuda gives in the name of Rabbi Yosei HaGelili. Whether the mishna’s sela is Tyrian or provincial, which changes the payment eightfold.  -/
namespace Talmud.TyrianOrProvincialSela
open Catalog

def paragraph11 : List String := ["תנן", "התם", "התוקע", "לחבירו", "נותן", "לו", "סלע", "ר'", "יהודה", "אומר", "משום", "ר\"י", "הגלילי", "מנה"]
def paragraph12 : List String := ["ההוא", "גברא", "דתקע", "לחבריה", "שלחיה", "רב", "טוביה", "בר", "מתנה", "לקמיה", "דרב", "יוסף", "סלע", "צורי", "תנן", "או", "סלע", "מדינה", "תנן"]

def words : List String := paragraph11 ++ paragraph12
abbrev slapFineHalfZuz (yehudaView tyrian : Bool) : Nat := if yehudaView then 200 else if tyrian then 8 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["ר'", "יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 24).take 2 = ["דרב", "יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((paragraph11.drop 11).take 2 = ["ר\"י", "הגלילי"]) else
  if p = «rav-toviya-b-mattana» then decide ((paragraph12.drop 5).take 4 = ["רב", "טוביה", "בר", "מתנה"]) else
  false

theorem textualCase (t : Bool) :
    (participant «rabbi-yose-hagelili» = true ∧
     participant «rav-toviya-b-mattana» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 5 = ["התוקע", "לחבירו", "נותן", "לו", "סלע"]) ∧
    (slapFineHalfZuz false true = 8 ∧ slapFineHalfZuz true t = 200)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (participant «rabbi-yose-hagelili» = true ∧
     participant «rav-toviya-b-mattana» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 26).take 7 = ["סלע", "צורי", "תנן", "או", "סלע", "מדינה", "תנן"]) ∧
    (slapFineHalfZuz false true = 8 * slapFineHalfZuz false false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TyrianOrProvincialSela
