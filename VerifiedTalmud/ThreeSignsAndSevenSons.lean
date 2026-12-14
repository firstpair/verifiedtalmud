import VerifiedTalmud.Catalog
/-! 79a:3–4. The three signs are mercy, shame and kindness. The verse counts the two sons of Rizpah and the five sons of Michal. Rav Huna explains how they were chosen. -/
namespace Talmud.ThreeSignsAndSevenSons
open Catalog

def paragraph3 : List String := ["אמר", "שלשה", "סימנים", "יש", "באומה", "זו", "הרחמנים", "והביישנין", "וגומלי", "חסדים", "רחמנים", "דכתיב", "(דברים", "יג,", "יח)", "ונתן", "לך", "רחמים", "ורחמך", "והרבך", "ביישנין", "דכתיב", "(שמות", "כ,", "כ)", "בעבור", "תהיה", "יראתו", "על", "פניכם", "גומלי", "חסדים", "דכתיב", "(בראשית", "יח,", "יט)", "למען", "אשר", "יצוה", "את", "בניו", "ואת", "ביתו", "וגו'", "כל", "שיש", "בו", "שלשה", "סימנים", "הללו", "ראוי", "להדבק", "באומה", "זו"]
def paragraph4 : List String := ["(שמואל", "ב", "כא,", "ח)", "ויקח", "המלך", "את", "שני", "בני", "רצפה", "בת", "איה", "אשר", "ילדה", "לשאול", "את", "ארמוני", "ואת", "מפיבושת", "ואת", "חמשת", "בני", "מיכל", "בת", "שאול", "אשר", "ילדה", "לעדריאל", "בן", "ברזילי", "המחולתי", "מאי", "שנא", "הני", "אמר", "רב", "הונא", "העבירום", "לפני", "ארון", "כל", "שארון", "קולטו", "למיתה", "כל", "שאין", "ארון", "קולטו", "לחיים"]

def words : List String := paragraph3 ++ paragraph4
abbrev fit (merciful bashful kind : Bool) := merciful && bashful && kind
abbrev handedOver (sonsOfRizpah sonsOfMichal : Nat) : Nat := sonsOfRizpah + sonsOfMichal

def inPassage (p : Person) : Bool :=
  if p = «rizpah-the-daughter-of-aiyah» then decide ((words.drop 63).take 3 = ["רצפה", "בת", "איה"]) else
  if p = «king-saul» then decide ((words.drop 68).take 1 = ["לשאול"]) else
  if p = «mefiboshet-son-of-saul» then decide ((words.drop 72).take 1 = ["מפיבושת"]) else
  if p = «mikhal» then decide ((words.drop 76).take 1 = ["מיכל"]) else
  if p = «adriel» then decide ((words.drop 81).take 1 = ["לעדריאל"]) else
  if p = «rav-huna» then decide ((words.drop 89).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (m b k : Bool) :
    (inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «mefiboshet-son-of-saul» = true ∧
     inPassage «mikhal» = true ∧
     inPassage «adriel» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 1).take 5 = ["שלשה", "סימנים", "יש", "באומה", "זו"]) ∧
    (fit m b k = true ↔ m = true ∧ b = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> cases k <;> decide

theorem consequence  :
    (inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «mefiboshet-son-of-saul» = true ∧
     inPassage «mikhal» = true ∧
     inPassage «adriel» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 74).take 3 = ["חמשת", "בני", "מיכל"]) ∧
    (handedOver 2 5 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSignsAndSevenSons
