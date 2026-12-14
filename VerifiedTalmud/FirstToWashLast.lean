import VerifiedTalmud.Catalog
/-! 43a:10–12. A true flag marks the diner who washed first in the final washing. Apply the rule in Rav’s name to two diners. Each is designated exactly when he washed first, so the failure of either is enough to block a joint designation. -/
namespace Talmud.FirstToWashLast
open Catalog

def paragraph10 : List String := ["והוא", "אומר", "על", "המוגמר", "כו':", "מדקתני", "והוא", "אומר", "על", "המוגמר", "מכלל", "דאיכא", "עדיף", "מיניה", "ואמאי"]
def paragraph11 : List String := ["הואיל", "והוא", "נטל", "ידיו", "תחלה", "באחרונה"]
def paragraph12 : List String := ["מסייע", "ליה", "לרב", "דאמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "הנוטל", "ידיו", "תחלה", "באחרונה", "הוא", "מזומן", "לברכה", "רב", "ורבי", "חייא", "הוו", "יתבי", "קמיה", "דרבי", "בסעודתא", "א\"ל", "רבי", "לרב", "קום", "משי", "ידך", "חזייה", "דהוה", "מרתת", "אמר", "ליה", "רבי", "חייא", "בר", "פחתי", "עיין", "בברכת", "מזונא", "קאמר", "לך:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev designated (washedFirst : Bool) := washedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 26).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 38).take 3 = ["רב", "ורבי", "חייא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 39).take 2 = ["ורבי", "חייא"]) else
  if p = «rabi» then decide ((words.drop 43).take 2 = ["קמיה", "דרבי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 6 = ["הואיל", "והוא", "נטל", "ידיו", "תחלה", "באחרונה"]) ∧
    (designated w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 31).take 7 = ["הנוטל", "ידיו", "תחלה", "באחרונה", "הוא", "מזומן", "לברכה"]) ∧
    ((designated a && designated b) = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FirstToWashLast
