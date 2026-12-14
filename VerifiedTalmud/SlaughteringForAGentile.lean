import VerifiedTalmud.Catalog
/-! 47a:5. The first flag says the slaughter was on a gentile’s behalf, the second selects Rabbi Eliezer’s view. The first Tanna validates it; Rabbi Eliezer disqualifies it. The first flag selects Rabbi Eliezer’s view, the second says the gentile presumably intends idol worship. For him that unspoken intention invalidates the slaughter performed by the Jew. -/
namespace Talmud.SlaughteringForAGentile
open Catalog

def words : List String := ["רבי", "אליעזר", "דתנן", "השוחט", "לעובד", "כוכבים", "שחיטתו", "כשרה", "ורבי", "אליעזר", "פוסל"]

abbrev slaughterValid (forGentile eliezerView : Bool) := !(forGentile && eliezerView)
abbrev intentInvalidates (eliezerView gentileThinksIdolatry : Bool) := eliezerView && gentileThinksIdolatry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 3 = ["ורבי", "אליעזר", "פוסל"]) else
  false

theorem textualCase (g e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 8 = ["השוחט", "לעובד", "כוכבים", "שחיטתו", "כשרה", "ורבי", "אליעזר", "פוסל"]) ∧
    (slaughterValid g e = false ↔ g = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (e t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["רבי", "אליעזר", "דתנן"]) ∧
    (intentInvalidates e t = true ↔ e = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

end Talmud.SlaughteringForAGentile
