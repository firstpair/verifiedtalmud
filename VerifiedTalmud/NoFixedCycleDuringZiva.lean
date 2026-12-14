import VerifiedTalmud.Catalog
/-! 39a:11–14. Count the menstruant, the zava, the one who watches a day for a day and the one who gave birth once each. Both the accustomed day and the day of the change are forbidden. Rav Huna bar Ḥiyya reports the rule in Shmuel’s name. -/
namespace Talmud.NoFixedCycleDuringZiva
open Catalog

def paragraph11 : List String := ["רבא", "אמר", "לומר", "שאינה", "מטמאה", "מעת", "לעת"]
def paragraph12 : List String := ["מיתיבי", "הנדה", "והזבה", "והשומרת", "יום", "כנגד", "יום", "והיולדת", "כולן", "מטמאות", "מעת", "לעת", "תיובתא"]
def paragraph13 : List String := ["רב", "הונא", "בר", "חייא", "אמר", "שמואל", "לומר", "שאינה", "קובעת", "לה", "וסת", "בתוך", "ימי", "זיבתה", "אמר", "רב", "יוסף", "לא", "שמיע", "לי", "הא", "שמעתתא"]
def paragraph14 : List String := ["א\"ל", "אביי", "את", "אמרת", "ניהלן", "ואהא", "אמרת", "לן", "היתה", "למודה", "להיות", "רואה", "יום", "ט\"ו", "(יום)", "ושינתה", "ליום", "כ'", "זה", "וזה", "אסורין", "לשמש", "שינתה", "פעמים", "ליום", "כ'", "זה", "וזה", "אסורין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev forbiddenDay (accustomed changed day : Nat) := decide (day = accustomed) || decide (day = changed)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "לומר"]) else
  if p = «rav-huna-b-chiya» then decide ((words.drop 20).take 4 = ["רב", "הונא", "בר", "חייא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 35).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 43).take 1 = ["אביי"]) else
  false

theorem textualCase (n z s y : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-b-chiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 11 = ["הנדה", "והזבה", "והשומרת", "יום", "כנגד", "יום", "והיולדת", "כולן", "מטמאות", "מעת", "לעת"]) ∧
    (n = 1 → z = 1 → s = 1 → y = 1 → n + z + s + y = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-b-chiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 60).take 4 = ["זה", "וזה", "אסורין", "לשמש"]) ∧
    (forbiddenDay 15 20 15 = true ∧ forbiddenDay 15 20 20 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFixedCycleDuringZiva
