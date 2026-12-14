import VerifiedTalmud.Catalog
/-! 82b:7–10. The flags mark asking on Rabbi Eliezer’s view and on the Rabbis’ view. He asks on both. The flags mark an exception and Rabbi Eliezer’s view. On both views betrothal is compared to divorce (“she goes out and becomes”), so betrothal with an exception fails. -/
namespace Talmud.ExceptionInBetrothalDilemma
open Catalog

def paragraph7 : List String := ["בעי", "רבי", "אבא", "בקידושין", "היאך", "תיבעי", "לר\"א", "תיבעי", "לרבנן"]
def paragraph8 : List String := ["תיבעי", "לר\"א", "עד", "כאן", "לא", "קאמר", "רבי", "אליעזר", "הכא", "אלא", "משום", "דכתיבי", "קראי", "אבל", "התם", "קנין", "מעליא", "בעינן", "או", "דלמא", "ויצאה", "והיתה"]
def paragraph9 : List String := ["תיבעי", "לרבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "הכא", "אלא", "דבעינן", "כריתות", "וליכא", "אבל", "התם", "קנין", "כל", "דהו", "או", "דלמא", "ויצאה", "והיתה"]
def paragraph10 : List String := ["לבתר", "דאיבעיא", "ליה", "הדר", "פשטה", "בין", "לרבי", "אליעזר", "בין", "לרבנן", "בעינן", "ויצאה", "והיתה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev askedFor (eliezerView rabbisView : Bool) : Bool := eliezerView || rabbisView
abbrev validWithException (exception eliezerView : Bool) : Bool := !exception

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["בעי", "רבי", "אבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 57).take 3 = ["בין", "לרבי", "אליעזר"]) else
  false

theorem textualCase (e r : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["בעי", "רבי", "אבא", "בקידושין", "היאך"]) ∧
    (askedFor e r = false ↔ e = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 57).take 8 = ["בין", "לרבי", "אליעזר", "בין", "לרבנן", "בעינן", "ויצאה", "והיתה"]) ∧
    (validWithException true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExceptionInBetrothalDilemma
