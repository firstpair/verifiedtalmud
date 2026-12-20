import VerifiedTalmud.Catalog
/-! 40a:9–10, 40a:11, 40a:17, 40a:27. After Reish Lakish’s objection concerning leaven, take the repetition to exclude the boiled preparation even without leaven. Compare the two tests on the same dough. Fix the prior boiling. Under the proposed Passover test the dough stays unleavened and is subsequently baked. Keep the meal-offering restriction separate. Compare the property consequence of consummation with the rule reserving property for a surviving father. Test acquisition of the special share only. Use the ensuing specification of the reciprocal kinship restrictions. For the sister, this bar concerns the participant in ḥalitza while the woman is alive. -/
namespace Talmud.BoiledDoughAndTwoFamilyRules
open Catalog

def paragraph9 : List String := ["האי", "חלוט", "היכי", "דמי", "אי", "מצה", "היא", "הא", "מצה", "היא", "ואי", "לא", "מצה", "היא", "מצות", "אמר", "רחמנא"]
def paragraph10 : List String := ["לא", "לעולם", "אימא", "לך", "מצה", "היא", "ולהכי", "תנא", "ביה", "קרא", "לעכב"]
def paragraph11 : List String := ["אלא", "חלוט", "מצה", "היא", "דקאמרינן", "למאי", "הלכתא", "לומר", "שאדם", "יוצא", "בה", "ידי", "חובתו", "בפסח", "אע\"פ", "דחלטיה", "מעיקרא", "כיון", "דהדר", "אפייה", "בתנור", "לחם", "עוני", "קרינא", "ביה", "ואדם", "יוצא", "בה", "ידי", "חובתו", "בפסח:"]
def paragraph17 : List String := ["הכונס", "את", "יבמתו", "וכו':", "מ\"ט", "(דברים", "כה,", "ו)", "יקום", "על", "שם", "אחיו", "אמר", "רחמנא", "והרי", "קם:"]
def paragraph27 : List String := ["מתני׳", "החולץ", "ליבמתו", "הוא", "אסור", "בקרובותיה", "והיא", "אסורה", "בקרוביו"]
def context40ap8 : List String := ["והכתיב", "(ויקרא", "ו,", "י)", "לא", "תאפה", "חמץ", "חלקם", "ואמר", "ריש", "לקיש", "ואפילו", "חלקם", "לא", "תאפה", "חמץ", "אלא", "רצה", "מצה", "אוכלה", "רצה", "חלוט", "אוכלה"]
def context40ap12 : List String := ["מתני׳", "החולץ", "ליבמתו", "הרי", "הוא", "כאחד", "מן", "האחין", "לנחלה", "ואם", "יש", "שם", "אב", "נכסים", "של", "אב", "הכונס", "את", "יבמתו", "זכה", "בנכסים", "של", "אחיו", "ר'", "יהודה", "אומר", "בין", "כך", "ובין", "כך", "אם", "יש", "שם", "אב", "נכסים", "של", "אב:"]
def context40bp1 : List String := ["הוא", "אסור", "באמה", "ובאם", "אמה", "ובאם", "אביה", "ובבתה", "ובבת", "בתה", "ובבת", "בנה", "ובאחותה", "בזמן", "שהיא", "קיימת", "והאחין", "מותרין"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph17 ++ paragraph27

def offering (unleavened boiled : Bool) := unleavened && !boiled
def passover (unleavened baked : Bool) := unleavened && baked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context40ap8.drop 8).take 3 = ["ואמר", "ריש", "לקיש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context40ap12.drop 24).take 2 = ["יהודה", "אומר"]) else
  false

theorem additionalExclusion (u b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context40ap8.drop 17).take 6 = ["רצה", "מצה", "אוכלה", "רצה", "חלוט", "אוכלה"] ∧
     (words.drop 0).take 4 = ["האי", "חלוט", "היכי", "דמי"] ∧
     (words.drop 23).take 5 = ["ולהכי", "תנא", "ביה", "קרא", "לעכב"]) ∧
    (offering u b ≠ u ↔ u = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases b <;> decide

theorem laterBaking (u baked : Bool) :
    ((words.drop 45).take 8 = ["כיון", "דהדר", "אפייה", "בתנור", "לחם", "עוני", "קרינא", "ביה"]) ∧
    (passover u baked ≠ offering u true ↔ u = true ∧ baked = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases baked <;> decide

theorem succession (married father : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context40ap12.drop 16).take 7 = ["הכונס", "את", "יבמתו", "זכה", "בנכסים", "של", "אחיו"] ∧
     (words.drop 67).take 8 = ["יקום", "על", "שם", "אחיו", "אמר", "רחמנא", "והרי", "קם:"]) ∧
    (married ≠ (married && !father) ↔ married = true ∧ father = true) := by
  refine ⟨by decide, ?_⟩
  cases married <;> cases father <;> decide

theorem sisterDuringLife (participant alive : Bool) :
    ((context40bp1.drop 12).take 6 = ["ובאחותה", "בזמן", "שהיא", "קיימת", "והאחין", "מותרין"] ∧
     (words.drop 78).take 6 = ["הוא", "אסור", "בקרובותיה", "והיא", "אסורה", "בקרוביו"]) ∧
    ((participant && alive) ≠ alive ↔ participant = false ∧ alive = true) := by
  refine ⟨by decide, ?_⟩
  cases participant <;> cases alive <;> decide

end Talmud.BoiledDoughAndTwoFamilyRules
