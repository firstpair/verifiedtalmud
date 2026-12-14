import VerifiedTalmud.Catalog
/-! 139a:15–17. Three questions: a canopy, hops in a vineyard, and a death on a Festival. Levi is identified as Levi ben Sisi. The flags mark revealing the leniency and an audience learned in Torah. The answer was sent by Rav Menashya, who is not in the catalog; since the askers were not learned, he wrote that no permitted aspect was found. -/
namespace Talmud.CanopyHopsAndTheFestivalDead
open Catalog

def paragraph15 : List String := ["שלחו", "ליה", "בני", "בשכר", "ללוי", "כילה", "מהו", "כשותא", "בכרמא", "מהו", "מת", "בי\"ט", "מהו"]
def paragraph16 : List String := ["אדאזיל", "נח", "נפשיה", "דלוי", "אמר", "שמואל", "לרב", "מנשיא", "אי", "חכימת", "שלח", "להו", "שלח", "להו", "כילה", "חזרנו", "על", "כל", "צידי", "כילה", "ולא", "מצינו", "לה", "צד", "היתר"]
def paragraph17 : List String := ["ולישלח", "להו", "כדרמי", "בר", "יחזקאל", "לפי", "שאינן", "בני", "תורה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev questions : List String := ["canopy", "hops in a vineyard", "dead on a Festival"]
abbrev canopyAnswer (revealLeniency learned : Bool) : String := if revealLeniency && learned then "permitted" else "no permitted aspect"

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 3).take 3 = ["בשכר", "ללוי", "כילה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 3 = ["אמר", "שמואל", "לרב"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 40).take 3 = ["כדרמי", "בר", "יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 5).take 8 = ["כילה", "מהו", "כשותא", "בכרמא", "מהו", "מת", "בי\"ט", "מהו"]) ∧
    (questions.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 43).take 4 = ["לפי", "שאינן", "בני", "תורה"]) ∧
    (canopyAnswer true false = "no permitted aspect" ∧ canopyAnswer true true = "permitted") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CanopyHopsAndTheFestivalDead
