import VerifiedTalmud.Catalog
/-! 44a:19–20. The first flag marks night, the second that the other is known to be human. Rabbi Yoḥanan forbids greeting another at night lest he be a demon. The first flag marks night, the second that the figure invoked the name of Heaven. The figure said “I am captain of the host of the Lord”, and it is a tradition that demons do not utter the name of Heaven in vain. -/
namespace Talmud.GreetingAtNightNearJericho
open Catalog

def paragraph19 : List String := ["(יהושע", "ה,", "יג)", "ויהי", "בהיות", "יהושע", "ביריחו", "וישא", "עיניו", "וירא", "וגו'", "ויאמר", "לא", "כי", "אני", "שר", "צבא", "ה'", "עתה", "באתי", "[ויפול", "יהושע", "אל", "פניו", "ארצה", "וישתחו]", "היכי", "עביד", "הכי", "והאמר", "רבי", "יוחנן", "אסור", "לו", "לאדם", "שיתן", "שלום", "לחבירו", "בלילה", "חיישינן", "שמא", "שד", "הוא"]
def paragraph20 : List String := ["שאני", "התם", "דקאמר", "ליה", "(יהושע", "ה,", "יד)", "אני", "שר", "צבא", "ה'", "עתה", "באתי", "וגו'", "ודילמא", "משקרי", "גמירי", "דלא", "מפקי", "שם", "שמים", "לבטלה"]

def words : List String := paragraph19 ++ paragraph20
abbrev mayGreet (night knownHuman : Bool) := !night || knownHuman
abbrev trusted (night invokesName : Bool) := !night || invokesName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["רבי", "יוחנן"]) else
  if p = «joshua» then decide ((words.drop 4).take 3 = ["בהיות", "יהושע", "ביריחו"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 32).take 7 = ["אסור", "לו", "לאדם", "שיתן", "שלום", "לחבירו", "בלילה"]) ∧
    (mayGreet true false = false ∧ mayGreet false k = true ∧ mayGreet true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 59).take 6 = ["גמירי", "דלא", "מפקי", "שם", "שמים", "לבטלה"]) ∧
    (trusted true true = true ∧ trusted true false = false ∧ trusted false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GreetingAtNightNearJericho
