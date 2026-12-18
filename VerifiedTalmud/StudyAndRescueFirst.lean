import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10a:13–14. A true flag means his mouth had fallen silent from study. A true flag means he was first to attempt a rescue. -/
namespace Talmud.StudyAndRescueFirst
open Catalog

def paragraph13 : List String := ["ואי", "בעית", "אימא", "מאי", "קולטין", "ממלאך", "המות", "כי", "הא", "דרב", "חסדא", "הוה", "יתיב", "וגריס", "בבי", "רב", "ולא", "הוה", "קא", "יכול", "שליחא", "[דמלאכא", "דמותא]", "למיקרב", "לגביה", "דלא", "הוה", "שתיק", "פומיה", "מגירסא", "סליק", "ויתיב", "אארזא", "דבי", "רב", "פקע", "ארזא", "ושתיק", "ויכיל", "ליה"]
def paragraph14 : List String := ["א\"ר", "תנחום", "בר", "חנילאי", "מפני", "מה", "זכה", "ראובן", "לימנות", "בהצלה", "תחלה", "מפני", "שהוא", "פתח", "בהצלה", "תחלה", "שנאמר", "(בראשית", "לז,", "כא)", "וישמע", "ראובן", "ויצילהו", "מידם"]

def words : List String := paragraph13 ++ paragraph14
abbrev canApproach (silent : Bool) := silent
abbrev listedFirst (openedRescue : Bool) := openedRescue

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 9).take 2 = ["דרב", "חסדא"]) else
  if p = «reuben» then decide ((words.drop 47).take 1 = ["ראובן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-tanchum-b-chanilai» then decide ((paragraph14.drop 1).take 3 = ["תנחום", "בר", "חנילאי"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-tanchum-b-chanilai» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «reuben» = true ∧
     (words.drop 25).take 5 = ["דלא", "הוה", "שתיק", "פומיה", "מגירסא"]) ∧
    (canApproach s = false ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (participant «rabbi-tanchum-b-chanilai» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «reuben» = true ∧
     (words.drop 51).take 5 = ["מפני", "שהוא", "פתח", "בהצלה", "תחלה"]) ∧
    (listedFirst o = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.StudyAndRescueFirst
