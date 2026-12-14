import VerifiedTalmud.Catalog
/-! 95b:10–11. The flag marks the case where the woman who left was only betrothed. The prohibition concerns the brother-in-law’s wife. Rabbi Yose forbids only where people might say the betrothal had a condition. For a married wife that cannot be said. -/
namespace Talmud.NappahaBetrothalReading
open Catalog

def paragraph10 : List String := ["רבי", "יצחק", "נפחא", "אמר", "לעולם", "אסיפא", "(הא", "דנסיב", "אשת", "גיסו", "והא", "דנסיב", "ארוסת", "גיסו)", "הא", "דאזלי", "ארוסתו", "וגיסו", "הא", "דאזלי", "אשתו", "וגיסו", "וקאמר", "תנא", "קמא", "לא", "שנא", "אשתו", "וגיסו", "ולא", "שנא", "ארוסתו", "וגיסו", "אשת", "גיסו", "אסירא", "ואשתו", "שריא"]
def paragraph11 : List String := ["וקאמר", "ליה", "רבי", "יוסי", "אשתו", "וגיסו", "דליכא", "למימר", "תנאה", "הוה", "ליה", "בנשואין", "דאינו", "פוסל", "על", "ידי", "אחר", "אינו", "פוסל", "על", "ידי", "עצמו", "ארוסתו", "וגיסו", "דאיכא", "למימר", "תנאה", "הוה", "ליה", "בקידושין", "ופוסל", "על", "ידי", "אחרים", "אף", "פוסל", "על", "ידי", "עצמו"]

def words : List String := paragraph10 ++ paragraph11
abbrev firstTannaForbids (_betrothed : Bool) := true
abbrev yoseForbids (betrothed : Bool) := betrothed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 1).take 2 = ["יצחק", "נפחא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 38).take 4 = ["וקאמר", "ליה", "רבי", "יוסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 11 = ["לא", "שנא", "אשתו", "וגיסו", "ולא", "שנא", "ארוסתו", "וגיסו", "אשת", "גיסו", "אסירא"]) ∧
    (firstTannaForbids b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 42).take 8 = ["אשתו", "וגיסו", "דליכא", "למימר", "תנאה", "הוה", "ליה", "בנשואין"] ∧
     (words.drop 60).take 8 = ["ארוסתו", "וגיסו", "דאיכא", "למימר", "תנאה", "הוה", "ליה", "בקידושין"]) ∧
    (yoseForbids b ≠ firstTannaForbids b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NappahaBetrothalReading
