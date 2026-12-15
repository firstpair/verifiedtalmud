import VerifiedTalmud.Catalog
/-! 4a:8–9. A minor who has reached the age of training is obligated, rabbinically; one who has not is exempt. The flags are adulthood, having reached the age of training, and a foul-smelling trade. Aḥerim exempt the dung gatherer, the copper refiner and the tanner from appearing, since they cannot go up together with all your males; whatever their age or training, a foul trade exempts. -/
namespace Talmud.MalesAndMalodorousTradesAtTheFestival
open Catalog

def paragraph8 : List String := ["אמר", "מר", "כל", "זכורך", "לרבות", "את", "הקטנים", "והתנן", "חוץ", "מחרש", "שוטה", "וקטן", "אמר", "אביי", "לא", "קשיא", "כאן", "בקטן", "שהגיע", "לחינוך", "כאן", "בקטן", "שלא", "הגיע", "לחינוך", "קטן", "שהגיע", "לחינוך", "דרבנן", "היא", "אין", "ה\"נ", "וקרא", "אסמכתא", "בעלמא"]
def paragraph9 : List String := ["ואלא", "קרא", "למאי", "אתא", "לכדאחרים", "(דתנן)", "אחרים", "אומרים", "המקמץ", "והמצרף", "נחשת", "והבורסי", "פטורין", "מן", "הראייה", "משום", "שנאמר", "(שמות", "כג,", "יז)", "כל", "זכורך", "מי", "שיכול", "לעלות", "עם", "כל", "זכורך", "יצאו", "אלו", "שאינן", "ראויין", "לעלות", "עם", "כל", "זכורך:"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustAppear (adult trained foulTrade : Bool) := (adult || trained) && !foulTrade

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 9 = ["כאן", "בקטן", "שהגיע", "לחינוך", "כאן", "בקטן", "שלא", "הגיע", "לחינוך"]) ∧
    (mustAppear false t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a t : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 43).take 7 = ["המקמץ", "והמצרף", "נחשת", "והבורסי", "פטורין", "מן", "הראייה"]) ∧
    (mustAppear a t true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.MalesAndMalodorousTradesAtTheFestival
