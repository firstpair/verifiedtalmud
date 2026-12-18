import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 62b:6. The baraita at 62b:5 allows separation only when the stipulation can take effect on detachment. Rabbi Eliezer ben Yaakov also accepts produce that reaches a third of its growth only later. Assume growth is not lost, so a third now implies a third later. Both conditions in the stipulation must be fulfilled: the produce reaches a third and is detached. -/
namespace Talmud.DetachedForAttachedAtOneThird
open Catalog

def words : List String := ["יתר", "על", "כן", "א\"ר", "אליעזר", "בן", "יעקב", "אפילו", "אמר", "פירות", "ערוגה", "זו", "תלושין", "יהיו", "תרומה", "על", "פירות", "ערוגה", "זו", "מחוברת", "פירות", "ערוגה", "זו", "מחוברת", "יהיו", "תרומה", "על", "פירות", "ערוגה", "זו", "תלושין", "לכשיביאו", "שליש", "ויתלשו", "והביאו", "שליש", "ונתלשו", "דבריו", "קיימין"]

abbrev tanna2147 (thirdNow detached : Bool) := thirdNow && detached
abbrev eliezer2147 (thirdLater detached : Bool) := thirdLater && detached

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-teruma-detached» then decide ((words.drop 3).take 4 = ["א\"ר", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase (n l d : Bool) :
    (inPassage «eliezer-ben-yaakov-teruma-detached» = true ∧
     (words.drop 0).take 7 = ["יתר", "על", "כן", "א\"ר", "אליעזר", "בן", "יעקב"] ∧
     (words.drop 31).take 3 = ["לכשיביאו", "שליש", "ויתלשו"]) ∧
    ((tanna2147 n d ≠ eliezer2147 l d ∧ (!n || l) = true) ↔ n = false ∧ l = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases l <;> cases d <;> decide

theorem consequence (l d : Bool) :
    (inPassage «eliezer-ben-yaakov-teruma-detached» = true ∧
     (words.drop 34).take 5 = ["והביאו", "שליש", "ונתלשו", "דבריו", "קיימין"]) ∧
    (eliezer2147 l d = true ↔ l = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

end Talmud.DetachedForAttachedAtOneThird
