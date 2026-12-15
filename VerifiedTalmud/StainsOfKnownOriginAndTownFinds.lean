import VerifiedTalmud.Catalog
/-! 56b:16–20. Use the revised reading following the objection. Known means traced to either community, as distinct from merely found in a town. Compare Meir with the Sages under the final reading for ordinary finds. -/
namespace Talmud.StainsOfKnownOriginAndTownFinds
open Catalog

def paragraph16 : List String := ["מבין", "ישראל", "וכו'", "ורבנן", "אי", "דישראל", "מטהרי", "דמאן", "מטמו"]
def paragraph17 : List String := ["חסורי", "מחסרא", "והכי", "קתני", "מבין", "ישראל", "טמא", "מבין", "הכותים", "רבי", "מאיר", "מטמא", "דכותים", "גרי", "אמת", "הן", "וחכמים", "מטהרין", "דכותים", "גרי", "אריות", "הן"]
def paragraph18 : List String := ["אי", "הכי", "שלא", "נחשדו", "על", "כתמיהן", "גרי", "אריות", "מבעי", "ליה"]
def paragraph19 : List String := ["אלא", "הכי", "קאמר", "מבין", "ישראל", "ומבין", "הכותים", "טמאין", "דכותים", "גרי", "אמת", "הן", "הנמצאין", "בערי", "ישראל", "טהורין", "שלא", "נחשדו", "על", "כתמיהם", "ואצנועי", "מצנעי", "להו"]
def paragraph20 : List String := ["הנמצאין", "בערי", "כותים", "רבי", "מאיר", "מטמא", "דנחשדו", "על", "כתמיהם", "וחכמים", "מטהרין", "שלא", "נחשדו", "על", "כתמיהן"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev impure (known samaritanTown meir : Bool) := known || (samaritanTown && meir)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (t m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 10 = ["אי", "הכי", "שלא", "נחשדו", "על", "כתמיהן", "גרי", "אריות", "מבעי", "ליה"] ∧
     (words.drop 41).take 8 = ["אלא", "הכי", "קאמר", "מבין", "ישראל", "ומבין", "הכותים", "טמאין"]) ∧
    (impure true t m = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

theorem consequence (k t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 53).take 4 = ["הנמצאין", "בערי", "ישראל", "טהורין"] ∧
     (words.drop 64).take 15 = ["הנמצאין", "בערי", "כותים", "רבי", "מאיר", "מטמא", "דנחשדו", "על", "כתמיהם", "וחכמים", "מטהרין", "שלא", "נחשדו", "על", "כתמיהן"]) ∧
    (impure k t true ≠ impure k t false ↔ k = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases t <;> decide

end Talmud.StainsOfKnownOriginAndTownFinds
