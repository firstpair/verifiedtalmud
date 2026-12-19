import VerifiedTalmud.Catalog
/-! 61b:11–12. Compare the initial narrow class with the baraita’s extension to converts and freed slaves. The classes label the alternatives in the exposition. In the resolution the priest puts his hands under the owner’s. Test two readings that would dispense with one participant while holding the prescribed arrangement fixed. -/
namespace Talmud.WhoPresentsAndWhoWaves
open Catalog

def paragraph11 : List String := ["תניא", "אידך", "בני", "ישראל", "אין", "לי", "אלא", "בני", "ישראל", "גרים", "ועבדים", "משוחררין", "מנין", "תלמוד", "לומר", "המקריב"]
def paragraph12 : List String := ["או", "אינו", "אלא", "זה", "כהן", "המקריב", "כשהוא", "אומר", "(ויקרא", "ז,", "ל)", "ידיו", "תביאנה", "הרי", "בעלים", "אמור", "הא", "כיצד", "כהן", "מניח", "ידיו", "תחת", "ידי", "הבעלים", "ומניף"]

def words : List String := paragraph11 ++ paragraph12
inductive Owner where
  | israelite | convert | freed
  deriving DecidableEq
def covered (expanded : Bool) (o : Owner) := expanded || o == .israelite
def lifting (owner priest : Bool) := owner && priest

theorem textualCase (o : Owner) :
    ((words.drop 2).take 14 = ["בני", "ישראל", "אין", "לי", "אלא", "בני", "ישראל", "גרים", "ועבדים", "משוחררין", "מנין", "תלמוד", "לומר", "המקריב"]) ∧
    (covered true o ≠ covered false o ↔ o = .convert ∨ o = .freed) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 19).take 3 = ["זה", "כהן", "המקריב"] ∧
     (words.drop 27).take 5 = ["ידיו", "תביאנה", "הרי", "בעלים", "אמור"] ∧
     (words.drop 34).take 7 = ["כהן", "מניח", "ידיו", "תחת", "ידי", "הבעלים", "ומניף"]) ∧
    (lifting a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhoPresentsAndWhoWaves
