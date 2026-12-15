import VerifiedTalmud.Catalog
/-! 47b:2–3. Rabbi (Yehuda HaNasi) says that in all these cases the homeowner is liable only if he accepted responsibility for safeguarding. The flags mark Rabbi’s view, permission to enter and acceptance of responsibility. The Gemara infers that he is liable only because he entered without permission; with permission he did not take on the safeguarding of the homeowner’s animal. -/
namespace Talmud.PotsInTheCourtyardWithPermission
open Catalog

def paragraph2 : List String := ["רבי", "אומר", "בכולן", "אינו", "חייב", "עד", "שיקבל", "עליו", "לשמור:"]
def paragraph3 : List String := ["גמ׳", "טעמא", "דשלא", "ברשות", "הא", "ברשות", "לא", "מיחייב", "בעל", "קדירות", "בנזקי", "בהמתו", "דבעל", "חצר", "ולא", "אמרינן", "קבולי", "קביל", "בעל", "קדירות", "נטירותא", "דבהמתו", "דבעל", "חצר"]

def words : List String := paragraph2 ++ paragraph3
abbrev homeownerLiable (rabbiView permitted accepted : Bool) : Bool := if rabbiView then accepted else permitted || accepted
abbrev potOwnerLiable (permitted accepted : Bool) : Bool := !permitted || accepted

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 3).take 5 = ["אינו", "חייב", "עד", "שיקבל", "עליו"]) ∧
    (homeownerLiable true p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 3 = ["טעמא", "דשלא", "ברשות"]) ∧
    (potOwnerLiable true false = false ∧ potOwnerLiable false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PotsInTheCourtyardWithPermission
