import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8a:13–14. The first flag records the view that a crooked alley counts as open at both ends. On the view that it counts as closed, a proper side post is needed. A rolled mat that the wind blows away does not qualify. -/
namespace Talmud.CrookedAlleyInSura
open Catalog

def paragraph13 : List String := ["מרימר", "פסיק", "לה", "לסורא", "באוזלי", "אמר", "חיישינן", "שמא", "יעלה", "הים", "שרטון"]
def paragraph14 : List String := ["ההוא", "מבוי", "עקום", "דהוה", "בסורא", "כרוך", "בודיא", "אותיבו", "ביה", "בעקמומיתיה", "אמר", "רב", "חסדא", "הא", "לא", "כרב", "ולא", "כשמואל", "לרב", "דאמר", "תורתו", "כמפולש", "צורת", "הפתח", "בעי", "לשמואל", "דאמר", "תורתו", "כסתום", "הני", "מילי", "לחי", "מעליא", "אבל", "האי", "כיון", "דנשיב", "ביה", "זיקא", "ושדי", "ליה", "לא", "כלום", "הוא"]

def words : List String := paragraph13 ++ paragraph14
abbrev valid (through properPost doorFrame : Bool) := if through then doorFrame else properPost

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 0).take 1 = ["מרימר"]) else
  if p = «rav-chisda» then decide ((words.drop 23).take 1 = ["חסדא"]) else
  if p = «rav» then decide ((words.drop 29).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 36).take 1 = ["לשמואל"]) else
  false

theorem textualCase (p d : Bool) :
    (inPassage «mareimar» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 7 = ["לרב", "דאמר", "תורתו", "כמפולש", "צורת", "הפתח", "בעי"]) ∧
    (valid true p d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (p d : Bool) :
    (inPassage «mareimar» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 8 = ["לשמואל", "דאמר", "תורתו", "כסתום", "הני", "מילי", "לחי", "מעליא"]) ∧
    (valid false p d = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.CrookedAlleyInSura
