import VerifiedTalmud.Catalog
/-! 68b:18–20. The number counts the guards. The verse names sixty, cited to show Solomon still feared Ashmedai. The flags mark the reading of king, commoner and king again, and which Amora holds it. Rav and Shmuel disagree: one says he ended a commoner, the other that he reigned again. Bathsheba is named among those he demanded. -/
namespace Talmud.SixtyMightyMenAroundTheBed
open Catalog

def paragraph18 : List String := ["וקא", "תבע", "להו", "בנידותייהו", "וקא", "תבע", "לה", "נמי", "לבת", "שבע", "אימיה", "אתיוה", "לשלמה", "והבו", "ליה", "עזקתא", "ושושילתא", "דחקוק", "עליה", "שם", "כי", "עייל", "חזייה", "פרח"]
def paragraph19 : List String := ["ואפילו", "הכי", "הוה", "ליה", "ביעתותא", "מיניה", "והיינו", "דכתיב", "(שיר", "השירים", "ג,", "ז)", "הנה", "מטתו", "שלשלמה", "ששים", "גבורים", "סביב", "לה", "מגבורי", "ישראל", "כולם", "אחוזי", "חרב", "מלומדי", "מלחמה", "איש", "חרבו", "על", "יריכו", "מפחד", "בלילות"]
def paragraph20 : List String := ["רב", "ושמואל", "חד", "אמר", "מלך", "והדיוט", "וחד", "אמר", "מלך", "והדיוט", "ומלך"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev guards (perSide sides : Nat) : Nat := perSide * sides
abbrev reignedAgain (kingCommonerKing : Bool) (oneView : Bool) : Bool := kingCommonerKing && oneView

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 11).take 2 = ["אתיוה", "לשלמה"]) else
  if p = «batsheva3» then decide ((words.drop 8).take 3 = ["לבת", "שבע", "אימיה"]) else
  if p = «rav» then decide ((words.drop 56).take 3 = ["רב", "ושמואל", "חד"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 57).take 3 = ["ושמואל", "חד", "אמר"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «batsheva3» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 39).take 4 = ["ששים", "גבורים", "סביב", "לה"]) ∧
    (guards 60 1 = 60 ∧ guards g 1 = g) := by
  refine ⟨by decide, ?_⟩
  unfold guards
  omega

theorem consequence (v : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «batsheva3» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 64).take 3 = ["מלך", "והדיוט", "ומלך"]) ∧
    (reignedAgain true true = true ∧ reignedAgain false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SixtyMightyMenAroundTheBed
