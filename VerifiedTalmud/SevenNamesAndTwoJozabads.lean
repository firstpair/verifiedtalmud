import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 123b:3, 123b:4. Count the names of the men of Manasseh in the reply about David. The second and fifth tokens agree. Give the two positions distinct index keys without deciding whether they designate different people. Removing the fifth token leaves no repeated spelling. Separate the four captains in Rav Yosef’s objection from Ishi their father and Hepher named alongside him in the reply. The fighting force is described as men of Simeon. The answer adduces Manasseh for the ancestry of Ishi. -/
namespace Talmud.SevenNamesAndTwoJozabads
open Catalog

def paragraph3 : List String := ["איתיביה", "(שמואל", "א", "ל,", "יז)", "ויכם", "דוד", "מהנשף", "ועד", "הערב", "למחרתם", "אמר", "ליה", "דאקריך", "נביאי", "לא", "אקריך", "כתובי", "דכתיב", "(דברי", "הימים", "א", "יב,", "כא)", "בלכתו", "אל", "צקלג", "נפלו", "עליו", "ממנשה", "עדנה", "ויוזבד", "וידיעאל", "ומיכאל", "ויוזבד", "ואליהוא", "וצלתי", "ראשי", "האלפים", "אשר", "למנשה"]
def paragraph4 : List String := ["מתיב", "רב", "יוסף", "(דברי", "הימים", "א", "ד,", "מב)", "ומהם", "מן", "בני", "שמעון", "הלכו", "להר", "שעיר", "אנשים", "חמש", "מאות", "ופלטיה", "ונעריה", "ורפיה", "ועזיאל", "בני", "ישעי", "בראשם", "ויכו", "את", "שארית", "הפלטה", "לעמלק", "וישבו", "שם", "עד", "היום", "הזה", "אמר", "רבה", "בר", "שילא", "ישעי", "מבני", "מנשה", "אתי", "דכתיב", "(דברי", "הימים", "א", "ה,", "כד)", "ובני", "מנשה", "חפר", "וישעי"]
def words : List String := paragraph3 ++ paragraph4

def roster := (paragraph3.drop 30).take 7
def positions : List Person :=
  [«adnah-manasseh»,«jozabad-manasseh-first»,«jediael-manasseh»,«michael-manasseh»,«jozabad-manasseh-second»,«elihu-manasseh»,«zillethai-manasseh»]
def four := (paragraph4.drop 18).take 4
def sons : List Person := [«pelatiah-son-of-ishi»,«neariah-son-of-ishi»,«rephaiah-son-of-ishi»,«uzziel»]
def commonEnd := (paragraph4.drop 29).take 6

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 6).take 1 = ["דוד"]) else
  if p = «manasseh-tribe» then decide ((words.drop 29).take 1 = ["ממנשה"]) else
  if p = «adnah-manasseh» then decide ((words.drop 30).take 1 = ["עדנה"]) else
  if p = «jozabad-manasseh-first» then decide ((words.drop 31).take 1 = ["ויוזבד"]) else
  if p = «jediael-manasseh» then decide ((words.drop 32).take 1 = ["וידיעאל"]) else
  if p = «michael-manasseh» then decide ((words.drop 33).take 1 = ["ומיכאל"]) else
  if p = «jozabad-manasseh-second» then decide ((words.drop 34).take 1 = ["ויוזבד"]) else
  if p = «elihu-manasseh» then decide ((words.drop 35).take 1 = ["ואליהוא"]) else
  if p = «zillethai-manasseh» then decide ((words.drop 36).take 1 = ["וצלתי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 42).take 2 = ["רב", "יוסף"]) else
  if p = «ishi-of-simeon» then decide ((words.drop 63).take 2 = ["בני", "ישעי"]) else
  if p = «pelatiah-son-of-ishi» then decide ((words.drop 59).take 1 = ["ופלטיה"]) else
  if p = «neariah-son-of-ishi» then decide ((words.drop 60).take 1 = ["ונעריה"]) else
  if p = «rephaiah-son-of-ishi» then decide ((words.drop 61).take 1 = ["ורפיה"]) else
  if p = «uzziel» then decide ((words.drop 62).take 1 = ["ועזיאל"]) else
  if p = «hepher-with-ishi» then decide ((words.drop 92).take 1 = ["חפר"]) else
  false

theorem twoPlacesOneSpelling :
    (inPassage «king-david» = true ∧
     inPassage «manasseh-tribe» = true ∧
     inPassage «adnah-manasseh» = true ∧
     inPassage «jozabad-manasseh-first» = true ∧
     inPassage «jediael-manasseh» = true ∧
     inPassage «michael-manasseh» = true ∧
     inPassage «jozabad-manasseh-second» = true ∧
     inPassage «elihu-manasseh» = true ∧
     inPassage «zillethai-manasseh» = true ∧
     (words.drop 5).take 2 = ["ויכם", "דוד"] ∧
     (words.drop 27).take 14 = ["נפלו", "עליו", "ממנשה", "עדנה", "ויוזבד", "וידיעאל", "ומיכאל", "ויוזבד", "ואליהוא", "וצלתי", "ראשי", "האלפים", "אשר", "למנשה"]) ∧
    (roster.length = 7 ∧ positions.length = roster.length ∧ positions.Nodup ∧ roster[1]? = roster[4]? ∧ positions[1]? ≠ positions[4]? ∧ (roster.take 4 ++ roster.drop 5).Nodup ∧ roster.count "ויוזבד" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem theCaptainsAndTheirFather :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ishi-of-simeon» = true ∧
     inPassage «pelatiah-son-of-ishi» = true ∧
     inPassage «neariah-son-of-ishi» = true ∧
     inPassage «rephaiah-son-of-ishi» = true ∧
     inPassage «uzziel» = true ∧
     inPassage «hepher-with-ishi» = true ∧
     (words.drop 41).take 3 = ["מתיב", "רב", "יוסף"] ∧
     (words.drop 50).take 3 = ["מן", "בני", "שמעון"] ∧
     (words.drop 59).take 7 = ["ופלטיה", "ונעריה", "ורפיה", "ועזיאל", "בני", "ישעי", "בראשם"] ∧
     (words.drop 80).take 4 = ["ישעי", "מבני", "מנשה", "אתי"] ∧
     (words.drop 90).take 4 = ["ובני", "מנשה", "חפר", "וישעי"]) ∧
    (four.length = sons.length ∧ sons.length = 4 ∧ (sons ++ [«ishi-of-simeon»,«hepher-with-ishi»]).Nodup ∧ paragraph4[23]? = paragraph4[39]? ∧ paragraph4[11]? ≠ paragraph4[41]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenNamesAndTwoJozabads
