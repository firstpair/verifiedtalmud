import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 131a:12–17. From the baraita raised by Rav Idi bar Avin to Rav Pappa, compare field gifts, poor tithe distributed at home, and the separate peer-to-peer exception. Mark selection only where expressly granted in this contrast. Use Rabbi Levi’s reading for forgotten produce and the olive analogy with Rabbi Yishmael’s school for the field edge. The grain list continues over the page. Distinguish fallen grapes from gleanings of grain. -/
namespace Talmud.WhoChoosesAndWhatRemains
open Catalog

def paragraph12 : List String := ["כולן", "אין", "בהם", "טובת", "הנאה", "לבעלים", "ואפילו", "עני", "שבישראל", "מוציאין", "מידו"]
def paragraph13 : List String := ["מעשר", "עני", "המתחלק", "בתוך", "ביתו", "יש", "בו", "טובת", "הנאה", "לבעלים", "ואפי'", "עני", "שבישראל", "מוציאין", "אותו", "מידו", "ושאר", "מתנות", "כהונה", "כגון", "הזרוע", "והלחיים", "והקבה", "אין", "מוציאין", "אותן", "(מידו)", "לא", "מכהן", "לכהן", "ולא", "מלוי", "ללוי"]
def paragraph14 : List String := ["ארבע", "מתנות", "שבכרם", "הפרט", "והעוללות", "והשכחה", "והפאה", "דכתיב", "(ויקרא", "יט,", "י)", "וכרמך", "לא", "תעולל", "ופרט", "כרמך", "לא", "תלקט"]
def paragraph15 : List String := ["וכתיב", "(דברים", "כד,", "כא)", "כי", "תבצור", "כרמך", "לא", "תעולל", "אחריך", "אמר", "ר'", "לוי", "אחריך", "זו", "שכחה"]
def paragraph16 : List String := ["פאה", "גמר", "אחריך", "אחריך", "מזית", "דכתיב", "(דברים", "כד,", "כ)", "כי", "תחבוט", "זיתך", "לא", "תפאר", "אחריך", "ותנא", "דבי", "ר'", "ישמעאל", "שלא", "תטול", "תפארתו", "ממנו"]
def paragraph17 : List String := ["שלשה", "שבתבואה", "הלקט"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context131ap11 : List String := ["יתיב", "רב", "פפא", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "רב", "אידי", "בר", "אבין", "לרב", "פפא", "ארבע", "מתנות", "עניים", "שבכרם", "הפרט", "והעוללות", "והשכחה", "והפאה", "ושלש", "שבתבואה", "הלקט", "והשכחה", "והפאה", "שנים", "שבאילן", "השכחה", "והפאה"]
def context131ap15 : List String := ["וכתיב", "(דברים", "כד,", "כא)", "כי", "תבצור", "כרמך", "לא", "תעולל", "אחריך", "אמר", "ר'", "לוי", "אחריך", "זו", "שכחה"]
def context131ap16 : List String := ["פאה", "גמר", "אחריך", "אחריך", "מזית", "דכתיב", "(דברים", "כד,", "כ)", "כי", "תחבוט", "זיתך", "לא", "תפאר", "אחריך", "ותנא", "דבי", "ר'", "ישמעאל", "שלא", "תטול", "תפארתו", "ממנו"]
def context131bp1 : List String := ["השכחה", "והפאה", "דכתיב", "(ויקרא", "כג,", "כב)", "ובקוצרכם", "את", "קציר", "ארצכם", "לא", "תכלה", "פאת", "שדך", "בקוצרך", "ולקט", "קצירך", "וגו'", "(דברים", "כד,", "יט)", "כי", "תקצור", "קצירך", "בשדך", "ושכחת", "עומר", "בשדה"]
inductive Distribution where
  | field | house | priestPeer
  deriving DecidableEq
inductive Gift where
  | singleGrape | cluster | grain | forgotten | edge
  deriving DecidableEq
def choice (d : Distribution) := d == .house
def recover (d : Distribution) := d != .priestPeer
def vine : List Gift := [.singleGrape,.cluster,.forgotten,.edge]
def crop : List Gift := [.grain,.forgotten,.edge]
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context131ap11.drop 0).take 3 = ["יתיב", "רב", "פפא"]) else
  if p = «rav-idi-bar-avin-unspecified» then decide ((context131ap11.drop 7).take 5 = ["איתיביה", "רב", "אידי", "בר", "אבין"]) else
  if p = «rabbi-levi» then decide ((context131ap15.drop 10).take 6 = ["אמר", "ר'", "לוי", "אחריך", "זו", "שכחה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context131ap16.drop 15).take 4 = ["ותנא", "דבי", "ר'", "ישמעאל"]) else
  false

theorem textualCase (d : Distribution) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-idi-bar-avin-unspecified» = true ∧
     (words.drop 0).take 6 = ["כולן", "אין", "בהם", "טובת", "הנאה", "לבעלים"] ∧
     (words.drop 11).take 5 = ["מעשר", "עני", "המתחלק", "בתוך", "ביתו"] ∧
     (words.drop 16).take 5 = ["יש", "בו", "טובת", "הנאה", "לבעלים"] ∧
     (words.drop 34).take 10 = ["אין", "מוציאין", "אותן", "(מידו)", "לא", "מכהן", "לכהן", "ולא", "מלוי", "ללוי"]) ∧
    (((context131ap11.drop 14).take 17 = ["ארבע", "מתנות", "עניים", "שבכרם", "הפרט", "והעוללות", "והשכחה", "והפאה", "ושלש", "שבתבואה", "הלקט", "והשכחה", "והפאה", "שנים", "שבאילן", "השכחה", "והפאה"]) ∧ ((choice d = true ∧ recover d = true) ↔ d = .house)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 44).take 3 = ["ארבע", "מתנות", "שבכרם"] ∧
     (words.drop 47).take 4 = ["הפרט", "והעוללות", "והשכחה", "והפאה"] ∧
     (words.drop 75).take 3 = ["אחריך", "זו", "שכחה"] ∧
     (words.drop 78).take 5 = ["פאה", "גמר", "אחריך", "אחריך", "מזית"] ∧
     (words.drop 97).take 4 = ["שלא", "תטול", "תפארתו", "ממנו"] ∧
     (words.drop 101).take 3 = ["שלשה", "שבתבואה", "הלקט"]) ∧
    (((context131ap11.drop 14).take 17 = ["ארבע", "מתנות", "עניים", "שבכרם", "הפרט", "והעוללות", "והשכחה", "והפאה", "ושלש", "שבתבואה", "הלקט", "והשכחה", "והפאה", "שנים", "שבאילן", "השכחה", "והפאה"] ∧ (context131bp1.drop 0).take 2 = ["השכחה", "והפאה"]) ∧ (vine.length = 4 ∧ crop.length = 3 ∧ vine.filter (fun x => crop.contains x) = [.forgotten,.edge])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoChoosesAndWhatRemains
