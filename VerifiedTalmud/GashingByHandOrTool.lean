import VerifiedTalmud.Catalog
/-! 21a:2–3. The first flag marks a gash for the dead, the second the use of an implement. Shmuel’s statement fixes the implement case. Follow the corrected version recited before Rabbi Yoḥanan. For idolatry a gash by hand is exempt. -/
namespace Talmud.GashingByHandOrTool
open Catalog

def paragraph2 : List String := ["אמר", "שמואל", "המשרט", "בכלי", "חייב", "מיתיבי", "שריטה", "וגדידה", "אחת", "היא", "אלא", "ששריטה", "ביד", "וגדידה", "בכלי", "הוא", "דאמר", "כרבי", "יוסי"]
def paragraph3 : List String := ["תני", "תנא", "קמיה", "דרבי", "יוחנן", "על", "מת", "בין", "ביד", "בין", "בכלי", "חייב", "על", "עבודת", "כוכבים", "ביד", "חייב", "בכלי", "פטור", "והא", "איפכא", "כתיב", "(מלכים", "א", "יח,", "כח)", "ויתגודדו", "כמשפטם", "בחרבות", "וברמחים", "אלא", "אימא", "ביד", "פטור", "בכלי", "חייב:"]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (forDead tool : Bool) := forDead || tool

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 1 = ["יוסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["המשרט", "בכלי", "חייב"]) ∧
    (liable d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 7 = ["על", "מת", "בין", "ביד", "בין", "בכלי", "חייב"] ∧
     (words.drop 51).take 4 = ["ביד", "פטור", "בכלי", "חייב:"]) ∧
    (liable d t = false ↔ d = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.GashingByHandOrTool
