import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:16. In the saying from the Land of Israel, Shechem marries and Mavgai bears the cost. Like the saying about Toviyya and Zigud, the two roles belong to distinct names. Only the unswapped order fits the verbs. The adage illustrates a burden borne by another. Test the further inference that the burdened party has no connection to the act. The next paragraph supplies a possible omission of that party’s own. -/
namespace Talmud.TheTwoRolesInTheAdage
open Catalog

def words : List String := ["התם", "אמרי", "שכם", "נסיב", "ומבגאי", "גזיר"]
def context11ap15 : List String := ["ואיכא", "דמתני", "כדי", "שיתפללו", "על", "בניהם", "שלא", "ימותו", "טעמא", "דמצלו", "הא", "לא", "מצלו", "מייתי", "מאי", "הוה", "ליה", "למעבד", "הכא", "אמרינן", "טוביה", "חטא", "וזיגוד", "מנגיד"]
def context11ap17 : List String := ["אמר", "ליה", "ההוא", "סבא", "מפירקיה", "דרבא", "שמיע", "לי", "שהיה", "להן", "לבקש", "רחמים", "על", "דורן", "ולא", "בקשו", "כי", "הא", "דההוא", "גברא", "דאכליה", "אריא", "ברחוק", "תלתא", "פרסי", "מיניה", "דר'", "יהושע", "בן", "לוי", "ולא", "אישתעי", "אליהו", "בהדיה", "תלתא", "יומי"]


def roles (flip : Bool) : Person × Person :=
  if flip then («mavgai»,«shechem») else («shechem»,«mavgai»)
def unconnected (same omission : Bool) := !same && !omission

def inPassage (p : Person) : Bool :=
  if p = «shechem» then decide ((words.drop 2).take 1 = ["שכם"]) else
  if p = «mavgai» then decide ((words.drop 4).take 1 = ["ומבגאי"]) else
  false

theorem twoNamesAndTwoVerbs (f : Bool) :
    (inPassage «shechem» = true ∧
     inPassage «mavgai» = true ∧
     (context11ap15.drop 20).take 4 = ["טוביה", "חטא", "וזיגוד", "מנגיד"] ∧
     (words.drop 0).take 6 = ["התם", "אמרי", "שכם", "נסיב", "ומבגאי", "גזיר"]) ∧
    ((roles f).1 ≠ (roles f).2 ∧ ((roles f).1 = «shechem» ∧ (roles f).2 = «mavgai» ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem answerByOmission (o : Bool) :
    (inPassage «shechem» = true ∧
     inPassage «mavgai» = true ∧
     (context11ap17.drop 8).take 8 = ["שהיה", "להן", "לבקש", "רחמים", "על", "דורן", "ולא", "בקשו"] ∧
     (words.drop 2).take 4 = ["שכם", "נסיב", "ומבגאי", "גזיר"]) ∧
    (unconnected false o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheTwoRolesInTheAdage
