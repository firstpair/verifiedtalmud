import VerifiedTalmud.Catalog
/-! 3a:15. The first flag marks that they are his students, the second that they heard the teaching from someone else. Rabbi Yoḥanan ben Beroka and Rabbi Elazar Ḥisma said they drink only from his waters, so nothing they had would be new to him. The first flag marks that the study hall met, the second that time has passed. Wherever the study hall meets there is some novelty, whoever its students are. -/
namespace Talmud.NoStudyHallWithoutNovelty
open Catalog

def words : List String := ["ת\"ר", "מעשה", "ברבי", "יוחנן", "בן", "ברוקה", "ורבי", "אלעזר", "(בן)", "חסמא", "שהלכו", "להקביל", "פני", "ר'", "יהושע", "בפקיעין", "אמר", "להם", "מה", "חידוש", "היה", "בבית", "המדרש", "היום", "אמרו", "לו", "תלמידיך", "אנו", "ומימיך", "אנו", "שותין", "אמר", "להם", "אף", "על", "פי", "כן", "אי", "אפשר", "לבית", "המדרש", "בלא", "חידוש"]

abbrev newToMaster (studentsOfMaster heardElsewhere : Bool) := !studentsOfMaster || heardElsewhere
abbrev hasNovelty (hallMet daysPass : Bool) := hallMet || (hallMet && daysPass)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 2).take 4 = ["ברבי", "יוחנן", "בן", "ברוקה"]) else
  if p = «rabbi-elazar-hisma» then decide ((words.drop 6).take 4 = ["ורבי", "אלעזר", "(בן)", "חסמא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 13).take 3 = ["ר'", "יהושע", "בפקיעין"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-elazar-hisma» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 5 = ["תלמידיך", "אנו", "ומימיך", "אנו", "שותין"]) ∧
    (newToMaster true false = false ∧ newToMaster false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-elazar-hisma» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 37).take 6 = ["אי", "אפשר", "לבית", "המדרש", "בלא", "חידוש"]) ∧
    (hasNovelty true d = true ∧ hasNovelty false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NoStudyHallWithoutNovelty
