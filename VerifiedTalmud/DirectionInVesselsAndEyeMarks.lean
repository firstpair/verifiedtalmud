import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:8, 38a:21. In Rabbi Yitzḥak bar Avin’s account of Ḥizkiyya’s testimony use the later qualification about rabbinic liquid impurity. Interior contact reaches both surfaces. Exterior contact alone leaves the interior unaffected. Within the mishna’s two descriptions, crossing from white into the dark part counts. The reverse alone does not. Other eyelid and eye categories in the list are independent. -/
namespace Talmud.DirectionInVesselsAndEyeMarks
open Catalog

def paragraph8 : List String := ["בשלמא", "כלי", "חרס", "גלי", "ביה", "רחמנא", "תוכו", "אלא", "כלי", "שטף", "מי", "גלי", "ביה", "רחמנא", "תוכו"]
def paragraph21 : List String := ["מתני׳", "הריס", "של", "עין", "שניקב", "שנפגם", "שנסדק", "הרי", "בעינו", "דק", "תבלול", "חלזון", "נחש", "עצב", "איזהו", "תבלול", "לבן", "הפוסק", "בסירא", "ונכנס", "בשחור", "שחור", "נכנס", "בלבן", "אינו", "מום:"]
def context38ap5 : List String := ["א\"ר", "יצחק", "בר", "אבין", "הכי", "קאמר", "כל", "שאין", "לו", "תוך", "בכלי", "חרס", "כנגדו", "בכלי", "שטף", "אין", "לו", "אחורים", "לחליקה", "נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]
def context38ap3 : List String := ["דתנן", "זו", "עדות", "העיד", "חזקיה", "אבי", "עקש", "לפני", "רבן", "גמליאל", "ביבנה", "שאמר", "משום", "רבן", "גמליאל", "הזקן", "כל", "שאין", "לו", "תוך", "בכלי", "חרס", "אין", "לו", "אחורים", "לחליקה", "נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]
def context38ap7 : List String := ["הא", "קמ\"ל", "דיש", "לו", "תוך", "הרי", "הוא", "ככלי", "חרס", "מה", "כלי", "חרס", "נטמא", "תוכו", "נטמא", "גבו", "לא", "נטמא", "תוכו", "לא", "נטמא", "גבו", "אף", "כלי", "שטף", "נטמא", "תוכו", "נטמא", "גבו", "לא", "נטמא", "תוכו", "לא", "נטמא", "גבו"]
def context38ap9 : List String := ["אי", "בטומאה", "דאורייתא", "ה\"נ", "הכא", "במאי", "עסקינן", "בטומאת", "משקין", "דרבנן", "דתנן", "כלי", "שנטמא", "אחוריו", "במשקין", "אחוריו", "טמאין", "תוכו", "אגנו", "אזנו", "וידיו", "טהורין", "נטמא", "תוכו", "כולו", "טמא"]
def words : List String := paragraph8 ++ paragraph21

def affected (inside exterior : Bool) := (inside, inside || exterior)
def crosses (whiteToDark _darkToWhite : Bool) := whiteToDark

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-avin» then decide ((context38ap5.drop 1).take 3 = ["יצחק", "בר", "אבין"]) else
  if p = «hezekiah-father-of-ikesh» then decide ((context38ap3.drop 4).take 3 = ["חזקיה", "אבי", "עקש"]) else
  false

theorem inside (inside outside : Bool) :
    (inPassage «rabbi-yitzhak-b-avin» = true ∧
     inPassage «hezekiah-father-of-ikesh» = true ∧
     (context38ap7.drop 12).take 4 = ["נטמא", "תוכו", "נטמא", "גבו"] ∧
     (context38ap9.drop 7).take 3 = ["בטומאת", "משקין", "דרבנן"] ∧
     (words.drop 1).take 6 = ["כלי", "חרס", "גלי", "ביה", "רחמנא", "תוכו"] ∧
     (words.drop 7).take 8 = ["אלא", "כלי", "שטף", "מי", "גלי", "ביה", "רחמנא", "תוכו"]) ∧
    ((affected inside outside).1 ≠ (affected inside outside).2 ↔ inside = false ∧ outside = true) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> cases outside <;> decide

theorem boundary (white dark : Bool) :
    ((words.drop 31).take 10 = ["לבן", "הפוסק", "בסירא", "ונכנס", "בשחור", "שחור", "נכנס", "בלבן", "אינו", "מום:"]) ∧
    (crosses white dark ≠ crosses dark white ↔ white ≠ dark) := by
  refine ⟨by decide, ?_⟩
  cases white <;> cases dark <;> decide

end Talmud.DirectionInVesselsAndEyeMarks
