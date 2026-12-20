import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:3, 19b:4, 19b:7–8. The cited ruling of Rabbi Elazar bar Minyumi might address only irregularity within the permitted place. The narrower and broader extrapolations separate if the line also goes outside it. This expresses the objection to extending the precedent. Use the edition’s identification of the letters with Rabbi Abba, Rav Kahana and Rav Yehuda and the next line’s seating. From the back of the group the questioner is between the other two distinct speakers. Rav Kahana’s questions and Rav Yehuda’s answers reach Rabbi Yoḥanan through Rabbi Abba and Rabbi Elazar. Represent the two phases in the proposed analogy by their eligibility. A test keyed to completion distinguishes precisely mixed sequences. The analogy is subsequently challenged. -/
namespace Talmud.ACombAndAPerforation
open Catalog

def paragraph3 : List String := ["ודלמא", "במקום", "שחיטה", "במקום", "שחיטה", "מאי", "למימרא", "מהו", "דתימא", "בעינן", "שחיטה", "מפורעת", "וליכא", "קמ\"ל"]
def paragraph4 : List String := ["(סימן", "בכ\"ד)"]
def paragraph7 : List String := ["שחט", "במקום", "נקב", "מהו", "א\"ל", "שחיטתו", "כשרה"]
def paragraph8 : List String := ["שחט", "ופגע", "בו", "נקב", "מהו", "א\"ל", "שחיטתו", "פסולה"]
def context19bp2 : List String := ["איקלע", "רב", "נחמן", "לסורא", "בעו", "מיניה", "שחט", "שליש", "והגרים", "שליש", "ושחט", "שליש", "מהו", "אמר", "להו", "לאו", "היינו", "דר'", "אלעזר", "בר", "מניומי", "דא\"ר", "אלעזר", "בר", "מניומי", "שחיטה", "העשויה", "כמסרק", "כשרה"]
def context19bp5 : List String := ["יתיב", "רבי", "אבא", "אחוריה", "דרב", "כהנא", "ויתיב", "רב", "כהנא", "קמיה", "דרב", "יהודה", "ויתיב", "וקאמר", "שחט", "שליש", "והגרים", "שליש", "ושחט", "שליש", "מהו", "א\"ל", "שחיטתו", "כשרה"]
def context19bp9 : List String := ["אזל", "רבי", "אבא", "אמרה", "קמיה", "דר'", "אלעזר", "אזל", "ר\"א", "אמרה", "קמיה", "דר'", "יוחנן", "א\"ל", "מאי", "שנא"]
def context19bp10 : List String := ["א\"ל", "שחט", "במקום", "נקב", "נעשה", "כמי", "ששחט", "עובד", "כוכבים", "וגמר", "ישראל", "שחט", "ופגע", "בו", "נקב", "נעשה", "כמי", "ששחט", "ישראל", "וגמר", "עובד", "כוכבים", "קרי", "עליה", "עובד", "כוכבים", "עובד", "כוכבים"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph7 ++ paragraph8

def inference (irregular outside general : Bool) := irregular && (!outside || general)
def decisive (initial finalSegment : Bool) := (initial, finalSegment).2
def seats : List Person := [«rabbi-abba», «rav-kahana-unspecified-bavli», «rav-yehudah-b-yechezkel»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-bar-minyumi» then decide ((context19bp2.drop 18).take 3 = ["אלעזר", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context19bp2.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-abba» then decide ((context19bp5.drop 1).take 2 = ["רבי", "אבא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context19bp5.drop 7).take 2 = ["רב", "כהנא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context19bp5.drop 10).take 2 = ["דרב", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context19bp9.drop 12).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context19bp9.drop 6).take 1 = ["אלעזר"]) else
  false

theorem scope (irregular outside : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-elazar-bar-minyumi» = true ∧
     (words.drop 0).take 7 = ["ודלמא", "במקום", "שחיטה", "במקום", "שחיטה", "מאי", "למימרא"] ∧
     (words.drop 9).take 3 = ["בעינן", "שחיטה", "מפורעת"]) ∧
    (inference irregular outside true ≠ inference irregular outside false ↔ irregular = true ∧ outside = true) := by
  refine ⟨by decide, ?_⟩
  cases irregular <;> cases outside <;> decide

theorem mnemonic :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 2 = ["(סימן", "בכ\"ד)"]) ∧
    (seats.Nodup ∧ seats[1]? = some «rav-kahana-unspecified-bavli» ∧ seats.reverse = [«rav-yehudah-b-yechezkel», «rav-kahana-unspecified-bavli», «rabbi-abba»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem oppositeOrder (a b : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context19bp10.drop 15).take 7 = ["נעשה", "כמי", "ששחט", "ישראל", "וגמר", "עובד", "כוכבים"] ∧
     (words.drop 16).take 7 = ["שחט", "במקום", "נקב", "מהו", "א\"ל", "שחיטתו", "כשרה"] ∧
     (words.drop 23).take 8 = ["שחט", "ופגע", "בו", "נקב", "מהו", "א\"ל", "שחיטתו", "פסולה"]) ∧
    ((decisive a b ≠ decisive b a ↔ a ≠ b) ∧ decisive false true = true ∧ decisive true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ACombAndAPerforation
