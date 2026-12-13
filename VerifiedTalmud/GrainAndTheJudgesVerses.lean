import VerifiedTalmud.Catalog
/-! 59a:10. Rav Ḥinnana bar Pappa reads the verse about impoverishment through the earlier references to sowing and encampment. His three citations from Judges 6 follow their order in the chapter. The homily makes the grain crisis necessary to its reading of this description of poverty. Necessity alone does not give the reverse implication. -/
namespace Talmud.GrainAndTheJudgesVerses
open Catalog

def words : List String := ["ואמר", "רב", "חיננא", "בר", "פפא", "לעולם", "יהא", "אדם", "זהיר", "בתבואה", "בתוך", "ביתו", "שלא", "נקראו", "ישראל", "דלים", "אלא", "על", "עסקי", "תבואה", "שנאמר", "(שופטים", "ו,", "ג)", "והיה", "אם", "זרע", "ישראל", "וגו'", "וכתיב", "(שופטים", "ו,", "ד)", "ויחנו", "עליהם", "וגו'", "וכתיב", "(שופטים", "ו,", "ו)", "וידל", "ישראל", "מאד", "מפני", "מדין"]

def stages : List Nat := [3,4,6]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 1).take 4 = ["רב", "חיננא", "בר", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 25).take 3 = ["אם", "זרע", "ישראל"] ∧
     (words.drop 33).take 2 = ["ויחנו", "עליהם"] ∧
     (words.drop 40).take 5 = ["וידל", "ישראל", "מאד", "מפני", "מדין"]) ∧
    (stages.Pairwise (· < ·) ∧ stages.getLast? = some 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 5).take 7 = ["לעולם", "יהא", "אדם", "זהיר", "בתבואה", "בתוך", "ביתו"] ∧
     (words.drop 12).take 8 = ["שלא", "נקראו", "ישראל", "דלים", "אלא", "על", "עסקי", "תבואה"]) ∧
    (¬ (∀ poor grain : Prop, (poor → grain) → (grain → poor))) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact h False True (fun _ => True.intro) True.intro

end Talmud.GrainAndTheJudgesVerses
