import VerifiedTalmud.Catalog
/-! 16b:19. The flags mark that Baruch ben Neriah was alive and that Torah study outweighs building the Temple. While both hold, Ezra stays. Rav and, in another version, Rav Shmuel bar Marta give the teaching. Study outweighs building, so with Baruch alive Ezra did not leave; once Baruch was gone he could. -/
namespace Talmud.StudyBeforeBuilding
open Catalog

def words : List String := ["אמר", "רב", "ואיתימא", "רב", "שמואל", "בר", "מרתא", "גדול", "תלמוד", "תורה", "יותר", "מבנין", "בית", "המקדש", "שכל", "זמן", "שברוך", "בן", "נריה", "קיים", "לא", "הניחו", "עזרא", "ועלה"]

abbrev ezraLeaves (baruchAlive studyOutweighs : Bool) := !(baruchAlive && studyOutweighs)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ואיתימא"]) else
  if p = «rebbi-samuel-b-martha» then decide ((words.drop 3).take 4 = ["רב", "שמואל", "בר", "מרתא"]) else
  if p = «barukh-ben-neriah» then decide ((words.drop 16).take 3 = ["שברוך", "בן", "נריה"]) else
  if p = «ezra» then decide ((words.drop 21).take 2 = ["הניחו", "עזרא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-samuel-b-martha» = true ∧
     inPassage «barukh-ben-neriah» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 14).take 10 = ["שכל", "זמן", "שברוך", "בן", "נריה", "קיים", "לא", "הניחו", "עזרא", "ועלה"]) ∧
    (ezraLeaves true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-samuel-b-martha» = true ∧
     inPassage «barukh-ben-neriah» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 7).take 7 = ["גדול", "תלמוד", "תורה", "יותר", "מבנין", "בית", "המקדש"]) ∧
    (ezraLeaves true true = false ∧ ezraLeaves false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StudyBeforeBuilding
