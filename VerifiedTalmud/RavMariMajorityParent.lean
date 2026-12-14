import VerifiedTalmud.Catalog
/-! 11b:3–4. One who strikes his father is executed, though the man may not be his father, because most acts of intercourse are with the husband. The first flag says we follow the majority, the second that paternity is certain. The plain רב מרי is the catalog’s rav-mari-b-rachel by assumption. Even then there is no guardian against forbidden relations, so certainty is never reached and the majority is still relied on. The first flag says the parents were imprisoned, the second that a guard could prevent forbidden relations. -/
namespace Talmud.RavMariMajorityParent
open Catalog

def paragraph3 : List String := ["רב", "מרי", "אמר", "אתיא", "(שמות", "כא,", "טו)", "ממכה", "אביו", "ואמו", "דאמר", "רחמנא", "קטליה", "וליחוש", "דלמא", "לאו", "אביו", "הוא", "אלא", "לאו", "משום", "דאמרינן", "זיל", "בתר", "רובא", "ורוב", "בעילות", "אחר", "הבעל"]
def paragraph4 : List String := ["ממאי", "דלמא", "כגון", "שהיו", "אביו", "ואמו", "חבושים", "בבית", "האסורין", "אפילו", "הכי", "אין", "אפוטרופוס", "לעריות"]

def words : List String := paragraph3 ++ paragraph4
abbrev executed (followMajority certainFather : Bool) : Bool := certainFather || followMajority
abbrev certainParent (imprisoned guardianForIllicit : Bool) : Bool := imprisoned && guardianForIllicit

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 0).take 3 = ["רב", "מרי", "אמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 25).take 4 = ["ורוב", "בעילות", "אחר", "הבעל"]) ∧
    (executed true f = true ∧ executed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 38).take 5 = ["אפילו", "הכי", "אין", "אפוטרופוס", "לעריות"]) ∧
    (certainParent i false = false ∧ certainParent true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RavMariMajorityParent
