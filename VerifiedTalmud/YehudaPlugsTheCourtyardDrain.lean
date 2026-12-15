import VerifiedTalmud.Catalog
/-! 35a:6–7. Rabbi Yehuda holds that blood does not nullify blood, so the fit blood in the mixture is not nullified by the exudate. The first flag is Rabbi Yehuda’s view; the second that fit blood is present in the mixture. The Rabbis answer that it is praise for the sons of Aaron to walk in blood up to their ankles. The first flag is that this reason of praise applies; the second that it is Passover eve. -/
namespace Talmud.YehudaPlugsTheCourtyardDrain
open Catalog

def paragraph6 : List String := ["אלא", "רבי", "יהודה", "לטעמיה", "דאמר", "אין", "דם", "מבטל", "דם"]
def paragraph7 : List String := ["אמר", "להם", "רבי", "יהודה", "לדבריכם", "למה", "פוקקין", "העזרה", "אמרו", "לו", "שבח", "הוא", "לבני", "אהרן", "שיהלכו", "עד", "ארכובותיהן", "בדם"]

def words : List String := paragraph6 ++ paragraph7
abbrev mixtureFit (yehudaView fitBloodPresent : Bool) : Bool := yehudaView && fitBloodPresent
abbrev plugDrain (courtyardPraise passoverEve : Bool) : Bool := courtyardPraise && passoverEve

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["אלא", "רבי", "יהודה", "לטעמיה", "דאמר", "אין", "דם", "מבטל", "דם"]) ∧
    (mixtureFit true true = true ∧ mixtureFit false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 8 = ["שבח", "הוא", "לבני", "אהרן", "שיהלכו", "עד", "ארכובותיהן", "בדם"]) ∧
    (plugDrain true true = true ∧ plugDrain false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.YehudaPlugsTheCourtyardDrain
