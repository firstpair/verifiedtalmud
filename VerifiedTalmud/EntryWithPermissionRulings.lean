import VerifiedTalmud.Catalog
/-! 48b:11–12. The first view makes the courtyard owner liable once he gave permission. Rabbi’s view, taken from the Mishnah, also requires that he accepted to guard. A true flag means the host said he would guard the ox. Then he is liable if it is injured and the entrant is exempt if it does damage; with the other wording the roles are reversed. -/
namespace Talmud.EntryWithPermissionRulings
open Catalog

def paragraph11 : List String := ["ואם", "הכניס", "ברשות", "בעל", "חצר", "חייב", "[כו']:", "איתמר", "רב", "אמר", "הלכתא", "כת\"ק", "ושמואל", "אמר", "הלכתא", "כרבי"]
def paragraph12 : List String := ["תנו", "רבנן", "כנוס", "שורך", "ושמרו", "הזיק", "חייב", "הוזק", "פטור", "כנוס", "שורך", "ואני", "אשמרנו", "הוזק", "חייב", "הזיק", "פטור"]

def words : List String := paragraph11 ++ paragraph12
abbrev firstView (permission accepted : Bool) := permission
abbrev rabbiView (permission accepted : Bool) := permission && accepted
abbrev entrantLiable (hostGuards : Bool) := !hostGuards
abbrev hostLiable (hostGuards : Bool) := hostGuards

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 3 = ["רב", "אמר", "הלכתא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabi» then decide ((words.drop 14).take 2 = ["הלכתא", "כרבי"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["ואם", "הכניס", "ברשות", "בעל", "חצר", "חייב"]) ∧
    ((rabbiView p a = true → firstView p a = true) ∧ firstView true false = true ∧ rabbiView true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 25).take 8 = ["כנוס", "שורך", "ואני", "אשמרנו", "הוזק", "חייב", "הזיק", "פטור"]) ∧
    (entrantLiable g ≠ hostLiable g ∧ (hostLiable g = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.EntryWithPermissionRulings
