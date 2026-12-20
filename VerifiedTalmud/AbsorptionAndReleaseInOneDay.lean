import VerifiedTalmud.Catalog
/-! 76a:3, 76a:16. The objection adds impairment even on the day of use to the impairment already conceded later. Rav Ashi distinguishes matter initially permitted from matter already forbidden. Test which case still has that objection once the prohibition is no longer present in its original form. -/
namespace Talmud.AbsorptionAndReleaseInOneDay
open Catalog

def paragraph3 : List String := ["ואידך", "קדירה", "בת", "יומא", "נמי", "מפגם", "פגמה"]
def paragraph16 : List String := ["ודקא", "קשיא", "לך", "דבעידנא", "דקא", "פליט", "איסורא", "קא", "פליט", "בעידנא", "דקא", "פליט", "לא", "איתיה", "לאיסורא", "בעיניה:"]
def context76ap1 : List String := ["בת", "יומא", "דלאו", "נותן", "טעם", "לפגם", "הוא"]
def context76ap15 : List String := ["רב", "אשי", "אמר", "לעולם", "כדאמרן", "מעיקרא", "הכא", "התירא", "בלע", "הכא", "איסורא", "בלע"]
def words : List String := paragraph3 ++ paragraph16

def impaired (alsoFresh sameDay : Bool) := alsoFresh || !sameDay
def currentProblem (prohibitedAtEntry intact : Bool) := prohibitedAtEntry || intact

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context76ap15.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem fresh (today : Bool) :
    ((context76ap1.drop 0).take 7 = ["בת", "יומא", "דלאו", "נותן", "טעם", "לפגם", "הוא"] ∧
     (words.drop 1).take 6 = ["קדירה", "בת", "יומא", "נמי", "מפגם", "פגמה"]) ∧
    (impaired true today ≠ impaired false today ↔ today = true) := by
  refine ⟨by decide, ?_⟩
  cases today <;> decide

theorem entry (atEntry : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context76ap15.drop 6).take 6 = ["הכא", "התירא", "בלע", "הכא", "איסורא", "בלע"] ∧
     (words.drop 16).take 7 = ["בעידנא", "דקא", "פליט", "לא", "איתיה", "לאיסורא", "בעיניה:"]) ∧
    (currentProblem atEntry false = atEntry) := by
  refine ⟨by decide, ?_⟩
  cases atEntry <;> decide

end Talmud.AbsorptionAndReleaseInOneDay
