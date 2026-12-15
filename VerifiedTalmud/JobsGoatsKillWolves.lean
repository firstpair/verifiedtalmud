import VerifiedTalmud.Catalog
/-! 15b:16–17. Job’s cattle broke the order of the world: elsewhere wolves kill goats, but Job’s goats killed wolves. The first flag is that the flock is Job’s; the second that the natural order is broken. All that Job has is in the Satan’s hand, only upon Job himself he may not lay a hand. The first flag is that the object is a possession; the second that it is Job’s own body. -/
namespace Talmud.JobsGoatsKillWolves
open Catalog

def paragraph16 : List String := ["מאי", "(איוב", "א,", "י)", "ומקנהו", "פרץ", "בארץ", "א\"ר", "יוסי", "בר", "חנינא", "מקנהו", "של", "איוב", "פרצו", "גדרו", "של", "עולם", "מנהגו", "של", "עולם", "זאבים", "הורגים", "העזים", "מקנהו", "של", "איוב", "עזים", "הורגים", "את", "הזאבים"]
def paragraph17 : List String := ["(איוב", "א,", "יא)", "ואולם", "שלח", "נא", "ידך", "וגע", "בכל", "אשר", "לו", "אם", "לא", "על", "פניך", "יברכך", "(איוב", "א,", "יב)", "ויאמר", "ה'", "אל", "השטן", "הנה", "כל", "אשר", "לו", "בידך", "רק", "אליו", "אל", "תשלח", "ידך", "וגו'", "(איוב", "א,", "יג)", "ויהי", "היום", "ובניו", "ובנותיו", "אוכלים", "ושותים", "יין", "בבית", "אחיהם", "הבכור", "ומלאך", "בא", "אל", "איוב", "ויאמר", "הבקר", "היו", "חורשות", "וגו'", "מאי", "הבקר", "היו", "חורשות", "והאתונות", "רועות", "על", "ידיהם", "א\"ר", "יוחנן", "מלמד", "שהטעימו", "הקב\"ה", "לאיוב"]

def words : List String := paragraph16 ++ paragraph17
abbrev goatsKillWolves (ofJob normBreached : Bool) := ofJob && normBreached
abbrev satanMayTouch (possession hisBody : Bool) := possession && !hisBody

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 4 = ["א\"ר", "יוסי", "בר", "חנינא"]) else
  if p = «job-of-uz» then decide ((words.drop 13).take 1 = ["איוב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 11).take 7 = ["מקנהו", "של", "איוב", "פרצו", "גדרו", "של", "עולם"]) ∧
    (goatsKillWolves true b = b ∧ goatsKillWolves false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 59).take 5 = ["רק", "אליו", "אל", "תשלח", "ידך"]) ∧
    (satanMayTouch p true = false ∧ satanMayTouch true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JobsGoatsKillWolves
