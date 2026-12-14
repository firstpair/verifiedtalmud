import VerifiedTalmud.Catalog
/-! 74b:1–3. The first two flags mark where he sleeps and where he eats. Ivut bar Ihi has no catalog entry. -/
namespace Talmud.SleepingPlaceOrBread
open Catalog

def paragraph1 : List String := ["אתא", "רב", "ענן", "שדיה", "אמר", "מבואה", "דדיירנא", "ביה", "ואתינא", "משמיה", "דמר", "שמואל", "ניתי", "רב", "ענן", "בר", "רב", "נישדייה", "מן", "שמע", "מינה", "לא", "קיבלה", "מיניה"]
def paragraph2 : List String := ["לעולם", "אימא", "לך", "קיבלה", "מינה", "והכא", "חזנא", "הוא", "דהוה", "אכיל", "נהמא", "בביתיה", "ואתי", "ביית", "בבי", "כנישתא"]
def paragraph3 : List String := ["ואיבות", "בר", "איהי", "סבר", "מקום", "פיתא", "גרים", "ושמואל", "לטעמיה", "דאמר", "מקום", "לינה", "גרים:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev dwells (sleeps eats followShmuel : Bool) := if followShmuel then sleeps else eats

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 1).take 3 = ["רב", "ענן", "שדיה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 47).take 1 = ["ושמואל"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 47).take 6 = ["ושמואל", "לטעמיה", "דאמר", "מקום", "לינה", "גרים:"]) ∧
    (dwells s e true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 44).take 3 = ["מקום", "פיתא", "גרים"]) ∧
    (dwells s e false = e) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.SleepingPlaceOrBread
