import VerifiedTalmud.Catalog
/-! 29b:12–13. The number counts those entering together; the flag says it was daytime. Even two entering by day were harmed, so daylight gave no protection. The number counts Rav Aḥa bar Ya’akov’s bows (he is named in the English, not in these Hebrew words); with each bow one of seven heads fell. -/
namespace Talmud.SevenHeadedDemonInAbayesHall
open Catalog

def paragraph12 : List String := ["שמע", "אביי", "דקא", "הוה", "אתי", "הוה", "ההוא", "מזיק", "בי", "רבנן", "דאביי", "דכי", "הוו", "עיילי", "בתרין", "אפי'", "ביממא", "הוו", "מיתזקי", "אמר", "להו", "לא", "ליתיב", "ליה", "אינש", "אושפיזא", "אפשר", "דמתרחיש", "ניסא"]
def paragraph13 : List String := ["על", "בת", "בההוא", "בי", "רבנן", "אידמי", "ליה", "כתנינא", "דשבעה", "רישוותיה", "כל", "כריעה", "דכרע", "נתר", "חד", "רישיה", "אמר", "להו", "למחר", "אי", "לא", "איתרחיש", "ניסא", "סכינתין"]

def words : List String := paragraph12 ++ paragraph13
abbrev harmed (entrants : Nat) (byDay : Bool) : Bool := decide (entrants ≥ 2)
abbrev headsLeft (bows : Nat) : Nat := 7 - bows

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["שמע", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 8 = ["דכי", "הוו", "עיילי", "בתרין", "אפי'", "ביממא", "הוו", "מיתזקי"]) ∧
    (harmed 2 true = true ∧ harmed 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 5 = ["אידמי", "ליה", "כתנינא", "דשבעה", "רישוותיה"]) ∧
    (headsLeft 7 = 0 ∧ headsLeft 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenHeadedDemonInAbayesHall
