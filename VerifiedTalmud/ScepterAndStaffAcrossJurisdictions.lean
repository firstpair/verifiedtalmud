import VerifiedTalmud.Catalog
/-! 5a:5–6. Here refers to Babylonia and there to the Land of Israel. Record the directions affirmatively stated in this passage. The scepter is associated with the exilarchs and the staff with Hillel’s descendants. The reverse direction is left for further inquiry. -/
namespace Talmud.ScepterAndStaffAcrossJurisdictions
open Catalog

def paragraph5 : List String := ["פשיטא", "מהכא", "להכא", "ומהתם", "להתם", "(מהני)", "ומהכא", "להתם", "(נמי)", "מהני", "דהכא", "שבט", "והתם", "מחוקק"]
def paragraph6 : List String := ["כדתניא", "(בראשית", "מט,", "י)", "לא", "יסור", "שבט", "מיהודה", "אלו", "ראשי", "גליות", "שבבבל", "שרודין", "את", "ישראל", "בשבט", "ומחוקק", "מבין", "רגליו", "אלו", "בני", "בניו", "של", "הלל", "שמלמדין", "תורה", "ברבים"]

def words : List String := paragraph5 ++ paragraph6
inductive Place where | babylonia | land deriving DecidableEq
open Place
abbrev stated (origin venue : Place) := origin = venue ∨ origin = babylonia

def inPassage (p : Person) : Bool :=
  if p = «judah» then decide ((words.drop 21).take 1 = ["מיהודה"]) else
  if p = «hillel» then decide ((words.drop 37).take 1 = ["הלל"]) else
  false

theorem textualCase  :
    (inPassage «judah» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 0).take 5 = ["פשיטא", "מהכא", "להכא", "ומהתם", "להתם"]) ∧
    (∀ p : Place, stated p p) := by
  refine ⟨by decide, ?_⟩
  intro p; exact Or.inl rfl

theorem consequence (a b : Place) :
    (inPassage «judah» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 6).take 4 = ["ומהכא", "להתם", "(נמי)", "מהני"] ∧
     (words.drop 18).take 8 = ["לא", "יסור", "שבט", "מיהודה", "אלו", "ראשי", "גליות", "שבבבל"] ∧
     (words.drop 33).take 5 = ["אלו", "בני", "בניו", "של", "הלל"]) ∧
    ((stated a b ∧ a ≠ b) ↔ a = babylonia ∧ b = land) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ScepterAndStaffAcrossJurisdictions
