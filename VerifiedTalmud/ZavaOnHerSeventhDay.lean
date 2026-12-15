import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:20–21. First flag: the person is impure from a creeping animal; second: she is a zava on her seventh day. One impure from a creeping animal is fit that evening, but a zava must wait until her offering the next day. Rav Adda bar Ahava, who objects, is left unnamed: the catalog’s two entries for him are identical. First flag: it is her eighth day; second: the presumption of Rav Shemaya that the priests offer the offerings before they rise. Though she lacks atonement, one slaughters for her. -/
namespace Talmud.ZavaOnHerSeventhDay
open Catalog

def paragraph20 : List String := ["והזבה", "שוחטין", "וכו':", "תני", "תנא", "קמיה", "דרב", "אדא", "בר", "אהבה", "והזבה", "שוחטין", "עליה", "בשביעי", "שלה", "אמר", "ליה", "זבה", "בשביעי", "שלה", "מי", "חזיא", "אפילו", "למאן", "דאמר", "שוחטין", "וזורקין", "על", "טמא", "שרץ", "הנ\"מ", "טמא", "שרץ", "דחזי", "לאורתא", "הא", "עד", "למחר", "דמתיא", "כפרה", "לא", "חזיא", "אימא", "בשמיני"]
def paragraph21 : List String := ["פשיטא", "מהו", "דתימא", "כיון", "דמחסרא", "כפרה", "לא", "קמ\"ל", "כדרב", "שמעיה"]

def words : List String := paragraph20 ++ paragraph21
abbrev fitAtNight (creepingImpure zavaSeventh : Bool) : Bool := creepingImpure && !zavaSeventh
abbrev slaughterFor (eighthDay priestsPresumed : Bool) : Bool := eighthDay && priestsPresumed

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 52).take 2 = ["כדרב", "שמעיה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 31).take 4 = ["טמא", "שרץ", "דחזי", "לאורתא"]) ∧
    (fitAtNight true false = true ∧ fitAtNight c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 45).take 9 = ["מהו", "דתימא", "כיון", "דמחסרא", "כפרה", "לא", "קמ\"ל", "כדרב", "שמעיה"]) ∧
    (slaughterFor true true = true ∧ slaughterFor false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ZavaOnHerSeventhDay
