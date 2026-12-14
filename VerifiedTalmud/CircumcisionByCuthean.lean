import VerifiedTalmud.Catalog
/-! 27a:2–4. The flag marks a Cuthean circumciser and a Jewish child. Rabbi Yose’s objection about intent is not modeled. The passage removes the contradiction by assigning the other teaching to Rabbi Yehuda the Prince. -/
namespace Talmud.CircumcisionByCuthean
open Catalog

def paragraph2 : List String := ["וסבר", "רבי", "יהודה", "כותי", "שפיר", "דמי", "והתניא", "ישראל", "מל", "את", "הכותי", "וכותי", "לא", "ימול", "ישראל", "מפני", "שמל", "לשם", "הר", "גרזים", "דברי", "רבי", "יהודה"]
def paragraph3 : List String := ["אמר", "לו", "רבי", "יוסי", "וכי", "היכן", "מצינו", "מילה", "מן", "התורה", "לשמה", "אלא", "מל", "והולך", "עד", "שתצא", "נשמתו"]
def paragraph4 : List String := ["אלא", "לעולם", "איפוך", "כדאפכינן", "מעיקרא", "ודקא", "קשיא", "דרבי", "יהודה", "אדר'", "יהודה", "ההיא", "דרבי", "יהודה", "הנשיא", "היא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev allowed (byCuthean : Bool) := !byCuthean
abbrev author (resolved : Bool) : Person := if resolved then «rabi» else «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 2 = ["רבי", "יוסי"]) else
  if p = «rabi» then decide ((words.drop 53).take 2 = ["יהודה", "הנשיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 7).take 8 = ["ישראל", "מל", "את", "הכותי", "וכותי", "לא", "ימול", "ישראל"]) ∧
    (allowed c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 51).take 5 = ["ההיא", "דרבי", "יהודה", "הנשיא", "היא"]) ∧
    (author true ≠ author false ∧ author true = «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisionByCuthean
