import VerifiedTalmud.Catalog
/-! 32b:4. The flags mark a Torah scroll and phylacteries or a mezuza. Phylacteries and mezuzot may be written from memory. Rabbi Yirmeya of the baraita and “our teacher” are not linked: the passage does not settle who they are. They need no scoring either. -/
namespace Talmud.TefillinWithoutACopy
open Catalog

def words : List String := ["תנאי", "היא", "דתניא", "ר'", "ירמיה", "אומר", "משום", "רבינו", "תפילין", "ומזוזות", "נכתבות", "שלא", "מן", "הכתב", "ואין", "צריכות", "שירטוט"]

abbrev needsCopy (scroll tefillinOrMezuza : Bool) : Bool := scroll && !tefillinOrMezuza
abbrev needsRuling (scroll tefillinOrMezuza : Bool) : Bool := scroll && !tefillinOrMezuza

theorem textualCase (t m : Bool) :
    ((words.drop 8).take 6 = ["תפילין", "ומזוזות", "נכתבות", "שלא", "מן", "הכתב"]) ∧
    (needsCopy t true = false ∧ (needsCopy true m = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

theorem consequence (t : Bool) :
    ((words.drop 14).take 3 = ["ואין", "צריכות", "שירטוט"]) ∧
    (needsRuling t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TefillinWithoutACopy
