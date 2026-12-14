import VerifiedTalmud.Catalog
/-! 60a:17–18. Record only the king, as the Gemara reads the verse. The messengers are not catalog people. A true flag means the speaker was a Jew. The Gemara therefore describes Rabshakeh as an apostate Jew. -/
namespace Talmud.HezekiahRending
open Catalog

def paragraph17 : List String := ["וכי", "קרעו", "בשעה", "ששמעו", "מאי", "הוי", "הא", "קא", "שמעי", "השתא", "לא", "ס\"ד", "דכתיב", "(מלכים", "ב", "יט,", "א)", "ויהי", "כשמוע", "המלך", "חזקיהו", "(את", "דברי", "רבשקה)", "ויקרע", "את", "בגדיו", "המלך", "חזקיהו", "קרע", "והם", "לא", "קרעו"]
def paragraph18 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "השומע", "אזכרה", "מפי", "העובד", "כוכבים", "אינו", "חייב", "לקרוע", "וא\"ת", "רבשקה", "ישראל", "מומר", "היה"]

def words : List String := paragraph17 ++ paragraph18
abbrev tore (p : Person) : Bool := decide (p = «hezekiah»)
abbrev mustTear (fromJew : Bool) := fromJew

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 20).take 1 = ["חזקיהו"]) else
  if p = «rabshakeh» then decide ((words.drop 47).take 1 = ["רבשקה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 34).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «hezekiah» = true ∧
     inPassage «rabshakeh» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 6 = ["המלך", "חזקיהו", "קרע", "והם", "לא", "קרעו"]) ∧
    (tore «hezekiah» = true ∧ tore «rabshakeh» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «rabshakeh» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 3 = ["אינו", "חייב", "לקרוע"]) ∧
    (mustTear j = false ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.HezekiahRending
