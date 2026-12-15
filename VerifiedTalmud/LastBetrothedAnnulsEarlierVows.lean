import VerifiedTalmud.Catalog
/-! 71a:1–2. The flag marks a woman who was once under her own authority. Unless she was, even after a hundred betrothals her father and last betrothed annul her vows. The flag is as before. Her vows upon her means vows already on her, made before this betrothal. -/
namespace Talmud.LastBetrothedAnnulsEarlierVows
open Catalog

def paragraph1 : List String := ["מתני׳", "נדרה", "והיא", "ארוסה", "נתגרשה", "בו", "ביום", "נתארסה", "בו", "ביום", "אפי'", "למאה", "אביה", "ובעלה", "האחרון", "מפירין", "נדריה", "זה", "הכלל", "כל", "שלא", "יצאה", "לרשות", "עצמה", "שעה", "אחת", "אביה", "ובעלה", "האחרון", "מפירין", "נדריה"]
def paragraph2 : List String := ["גמ׳", "מנלן", "דארוס", "אחרון", "מיפר", "נדרים", "שנראו", "לארוס", "ראשון", "אמר", "שמואל", "אמר", "קרא", "(במדבר", "ל,", "ז)", "ואם", "היו", "תהיה", "לאיש", "ונדריה", "עליה", "נדרים", "שהיו", "עליה", "כבר", "דלמא", "הני", "מילי", "שלא", "נראו", "לארוס", "ראשון", "אבל", "נדרים", "שנראו", "לארוס", "ראשון", "לא", "מצי", "מיפר", "ארוס", "אחרון"]

def words : List String := paragraph1 ++ paragraph2
abbrev annulBy (wentOutOnHerOwn : Bool) : Bool := !wentOutOnHerOwn

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 41).take 1 = ["שמואל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 12 = ["כל", "שלא", "יצאה", "לרשות", "עצמה", "שעה", "אחת", "אביה", "ובעלה", "האחרון", "מפירין", "נדריה"]) ∧
    (annulBy w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 51).take 6 = ["ונדריה", "עליה", "נדרים", "שהיו", "עליה", "כבר"]) ∧
    (annulBy false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LastBetrothedAnnulsEarlierVows
