import VerifiedTalmud.Catalog
/-! 33b:6. From 33b:5 the son is Rav Yehuda, his father Rav Yechezkel and his teacher Shmuel. Assume the son sees his father and Shmuel rises whenever he sees him. Shmuel waives concern for his own honor here. No conclusion about all sons who teach their fathers follows. -/
namespace Talmud.StandingWhenTheTeacherCannotSee
open Catalog

def words : List String := ["אלא", "מאי", "קאמר", "ליה", "הכי", "קאמר", "ליה", "זימנין", "דאתי", "מאחורי", "קום", "את", "מקמיה", "ולא", "תיחוש", "ליקרא", "דידי"]

abbrev stand1576 (fatherPresent teacherSees : Bool) := (fatherPresent, fatherPresent && teacherSees)
def inPassage (p : Person) : Bool := [«shmuel-(amora)»,«rav-yehudah-b-yechezkel»,«rav-yechezkel»].contains p

theorem textualCase (p s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yechezkel» = true ∧
     (words.drop 7).take 6 = ["זימנין", "דאתי", "מאחורי", "קום", "את", "מקמיה"]) ∧
    (stand1576 p s = (true,false) ↔ p = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (p s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yechezkel» = true ∧
     (words.drop 10).take 7 = ["קום", "את", "מקמיה", "ולא", "תיחוש", "ליקרא", "דידי"]) ∧
    ((stand1576 p s).1 = (stand1576 p (!s)).1) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.StandingWhenTheTeacherCannotSee
