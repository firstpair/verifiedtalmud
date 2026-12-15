import VerifiedTalmud.Catalog
/-! 26a:11–13. Fix the shofar outside and vary whether its purpose is remembrance. Separate the disqualifying inner-service analogy from a distinctive naming objection. -/
namespace Talmud.RemembranceAndTheOuterHorn
open Catalog

def paragraph11 : List String := ["והא", "איכא", "בגדי", "זהב", "מבחוץ", "מבפנים", "קא", "אמרינן", "שופר", "נמי", "מבחוץ", "הוא", "כיון", "דלזכרון", "הוא", "כבפנים", "דמי"]
def paragraph12 : List String := ["והא", "תנא", "מפני", "שהוא", "קרן", "קאמר", "חדא", "ועוד", "קאמר", "חדא", "דאין", "קטיגור", "נעשה", "סניגור", "ועוד", "מפני", "שהוא", "קרן"]
def paragraph13 : List String := ["ור'", "יוסי", "אמר", "לך", "דקא", "אמרת", "אין", "קטיגור", "נעשה", "סניגור", "הני", "מילי", "מבפנים", "והאי", "שופר", "מבחוץ", "הוא", "ודקא", "אמרת", "מפני", "שהוא", "קרן", "כל", "השופרות", "נמי", "אקרו", "קרן"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev treatedInside (inside remembrance extendRule : Bool) := inside || (remembrance && extendRule)
abbrev objections (likeInside exclusiveHorn : Bool) := likeInside || exclusiveHorn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 36).take 1 = ["יוסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 9 = ["שופר", "נמי", "מבחוץ", "הוא", "כיון", "דלזכרון", "הוא", "כבפנים", "דמי"] ∧
     (words.drop 45).take 7 = ["הני", "מילי", "מבפנים", "והאי", "שופר", "מבחוץ", "הוא"]) ∧
    (treatedInside false r true ≠ treatedInside false r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 9 = ["חדא", "דאין", "קטיגור", "נעשה", "סניגור", "ועוד", "מפני", "שהוא", "קרן"] ∧
     (words.drop 57).take 5 = ["כל", "השופרות", "נמי", "אקרו", "קרן"]) ∧
    (objections (treatedInside false true e) h = false ↔ e = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

end Talmud.RemembranceAndTheOuterHorn
