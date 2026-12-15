import VerifiedTalmud.Catalog
/-! 31a:3–5. Abaye’s example has unknown order of deaths. The cited ruling still excludes levirate marriage. Model only the precaution against inferring permission from halitza. Compare frequent divorce and rare collapse under the reply, holding the proposed requirement fixed. -/
namespace Talmud.CollapseAndTheConcernAboutMistakenPermission
open Catalog

def paragraph3 : List String := ["איתיביה", "אביי", "נפל", "הבית", "עליו", "ועל", "בת", "אחיו", "ואין", "ידוע", "איזה", "מהם", "מת", "ראשון", "צרתה", "חולצת", "ולא", "מתייבמת"]
def paragraph4 : List String := ["אמאי", "הכא", "נמי", "נימא", "אשה", "זו", "בחזקת", "היתר", "לשוק", "עומדת", "ומספק", "אתה", "בא", "לאוסרה", "אל", "תאסרנה", "מספק"]
def paragraph5 : List String := ["וכי", "תימא", "ה\"נ", "לחומרא", "חומרא", "דאתי", "לידי", "קולא", "הוא", "שאם", "אתה", "אומר", "חולצת", "מתייבמת", "גירושין", "דשכיחי", "גזרו", "בהו", "רבנן", "מפולת", "דלא", "שכיחי", "לא", "גזרו", "בהו", "רבנן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev precaution (frequent requiresRelease : Bool) := frequent && requiresRelease

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["איתיביה", "אביי", "נפל", "הבית", "עליו", "ועל", "בת", "אחיו"] ∧
     (words.drop 14).take 4 = ["צרתה", "חולצת", "ולא", "מתייבמת"] ∧
     (words.drop 54).take 7 = ["מפולת", "דלא", "שכיחי", "לא", "גזרו", "בהו", "רבנן"]) ∧
    (precaution false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 39).take 5 = ["חומרא", "דאתי", "לידי", "קולא", "הוא"] ∧
     (words.drop 49).take 12 = ["גירושין", "דשכיחי", "גזרו", "בהו", "רבנן", "מפולת", "דלא", "שכיחי", "לא", "גזרו", "בהו", "רבנן"]) ∧
    (precaution true h ≠ precaution false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CollapseAndTheConcernAboutMistakenPermission
