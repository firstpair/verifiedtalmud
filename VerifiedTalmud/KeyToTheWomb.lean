import VerifiedTalmud.Catalog
/-! 45a:19. The first flag marks the analogy of a house that has a key, the second the verse “and He opened her womb”; with both, a woman has a key as well. The students found no key when they examined the body (first flag false); Rabbi Akiva’s view still stands if the small limb dissolved when the body was boiled (second flag). The students are those of the Tanna Rabbi Yishmael ben Elisha. -/
namespace Talmud.KeyToTheWomb
open Catalog

def words : List String := ["רבי", "עקיבא", "אומר", "כשם", "שמפתח", "לבית", "כך", "מפתח", "לאשה", "שנאמר", "(בראשית", "ל,", "כב)", "ויפתח", "את", "רחמה", "לרבי", "עקיבא", "קשיא", "דתלמידי", "רבי", "ישמעאל", "דלמא", "איידי", "דזוטרא", "אתמוחי", "מתמח"]

abbrev womanHasKey (houseHasKey verseOpensWomb : Bool) := houseHasKey && verseOpensWomb
abbrev akivaStands (studentsFoundKey keyDissolved : Bool) := studentsFoundKey || keyDissolved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["רבי", "עקיבא", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 19).take 3 = ["דתלמידי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 6 = ["כשם", "שמפתח", "לבית", "כך", "מפתח", "לאשה"]) ∧
    (womanHasKey true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 5 = ["דלמא", "איידי", "דזוטרא", "אתמוחי", "מתמח"]) ∧
    (akivaStands false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.KeyToTheWomb
