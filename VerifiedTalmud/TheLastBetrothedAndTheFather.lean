import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoPartnersInAnnulment
/-! 71a:3, 71a:5. Within the same-day series, the proposed extension includes vows already disclosed to an earlier betrothed. Keep the separate condition that the woman has had no interval of independent authority. For the reported transfer after a death, Rabbi Natan attributes the father’s ability to complete the act alone to Beit Shammai. Compare Beit Hillel’s joint requirement with a final betrothed, assuming no competing ratification. -/
namespace Talmud.TheLastBetrothedAndTheFather
open Catalog

def paragraph3 : List String := ["עליה", "קרא", "יתירא", "הוא"]
def paragraph5 : List String := ["א\"ר", "נתן", "הן", "הן", "דברי", "בית", "שמאי", "אבל", "בית", "הלל", "אומרים", "אין", "יכול", "להפר", "במאי", "פליגי"]
def context71ap2 : List String := ["גמ׳", "מנלן", "דארוס", "אחרון", "מיפר", "נדרים", "שנראו", "לארוס", "ראשון", "אמר", "שמואל", "אמר", "קרא", "(במדבר", "ל,", "ז)", "ואם", "היו", "תהיה", "לאיש", "ונדריה", "עליה", "נדרים", "שהיו", "עליה", "כבר", "דלמא", "הני", "מילי", "שלא", "נראו", "לארוס", "ראשון", "אבל", "נדרים", "שנראו", "לארוס", "ראשון", "לא", "מצי", "מיפר", "ארוס", "אחרון"]
def context71ap1 : List String := ["מתני׳", "נדרה", "והיא", "ארוסה", "נתגרשה", "בו", "ביום", "נתארסה", "בו", "ביום", "אפי'", "למאה", "אביה", "ובעלה", "האחרון", "מפירין", "נדריה", "זה", "הכלל", "כל", "שלא", "יצאה", "לרשות", "עצמה", "שעה", "אחת", "אביה", "ובעלה", "האחרון", "מפירין", "נדריה"]
def context71ap4 : List String := ["תניא", "כוותיה", "דשמואל", "נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה", "כיצד", "שמע", "אביה", "והפר", "לה", "ולא", "הספיק", "הבעל", "לשמוע", "עד", "שמת", "ונתארסה", "בו", "ביום", "ואפי'", "מאה", "פעמים", "אביה", "ובעלה", "האחרון", "מפירין", "נדריה", "שמע", "בעלה", "והפר", "לה", "ולא", "הספיק", "האב", "לשמוע", "עד", "שמת", "הבעל", "חוזר", "האב", "ומפר", "חלקו", "של", "בעל"]
def context71bp1 : List String := ["בית", "שמאי", "סברי", "נדרים", "נמי", "שראוי", "לארוס", "נתרוקנה", "רשות", "לאב", "ומיגז", "גייז", "בית", "הלל", "סברי", "אביה", "ובעלה", "אחרון", "מפירין", "נדריה", "ולא", "מיגז", "גייז"]
def words : List String := paragraph3 ++ paragraph5

open TwoPartnersInAnnulment
def lastEligible (gap seen extension : Bool) := !gap && (!seen || extension)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context71ap2.drop 9).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 4).take 2 = ["א\"ר", "נתן"]) else
  false

theorem extraPhrase (g s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context71ap1.drop 19).take 7 = ["כל", "שלא", "יצאה", "לרשות", "עצמה", "שעה", "אחת"] ∧
     (context71ap2.drop 6).take 3 = ["שנראו", "לארוס", "ראשון"] ∧
     (words.drop 0).take 4 = ["עליה", "קרא", "יתירא", "הוא"]) ∧
    (lastEligible g s true ≠ lastEligible g s false ↔ g = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem share (f b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (context71ap4.drop 42).take 6 = ["חוזר", "האב", "ומפר", "חלקו", "של", "בעל"] ∧
     (context71bp1.drop 12).take 8 = ["בית", "הלל", "סברי", "אביה", "ובעלה", "אחרון", "מפירין", "נדריה"] ∧
     (words.drop 6).take 12 = ["הן", "הן", "דברי", "בית", "שמאי", "אבל", "בית", "הלל", "אומרים", "אין", "יכול", "להפר"]) ∧
    (f ≠ joint f b true ↔ f = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.TheLastBetrothedAndTheFather
