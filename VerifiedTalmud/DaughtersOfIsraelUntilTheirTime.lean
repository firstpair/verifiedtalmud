import VerifiedTalmud.Catalog
/-! 10b:9–10. The flag marks that the girl has reached maturity. Before maturity she is presumed pure and women do not examine her; after it, the presumption is impurity and women examine her. The flag of byHand marks the view of Rabbi Yehuda. He says they do not examine by hand, which may injure them, but anoint them with oil and they are examined of themselves; the first tanna does not forbid it. -/
namespace Talmud.DaughtersOfIsraelUntilTheirTime
open Catalog

def paragraph9 : List String := ["תנו", "רבנן", "חזקה", "בנות", "ישראל", "עד", "שלא", "הגיעו", "לפרקן", "הרי", "הן", "בחזקת", "טהרה", "ואין", "הנשים", "בודקות", "אותן", "משהגיעו", "לפרקן", "הרי", "הן", "בחזקת", "טומאה", "ונשים", "בודקות", "אותן"]
def paragraph10 : List String := ["רבי", "יהודה", "אומר", "אין", "בודקין", "אותן", "ביד", "מפני", "שמעוותות", "אותן", "אלא", "סכות", "אותן", "בשמן", "מבפנים", "ומקנחות", "אותן", "מבחוץ", "והן", "נבדקות", "מאיליהן"]

def words : List String := paragraph9 ++ paragraph10
abbrev presumedPure (mature : Bool) : Bool := !mature
abbrev womenExamine (mature : Bool) : Bool := mature
abbrev byHand (yehuda : Bool) : Bool := !yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 1 = ["יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 8 = ["עד", "שלא", "הגיעו", "לפרקן", "הרי", "הן", "בחזקת", "טהרה"]) ∧
    (presumedPure m = !(womenExamine m)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 7 = ["אין", "בודקין", "אותן", "ביד", "מפני", "שמעוותות", "אותן"]) ∧
    (byHand true = false ∧ byHand false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughtersOfIsraelUntilTheirTime
