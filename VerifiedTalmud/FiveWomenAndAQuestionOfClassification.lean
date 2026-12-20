import VerifiedTalmud.Catalog
/-! 117a:8–9, 117a:10–11, 117a:12. Normalize the five relationship descriptions by dropping conjunctions. For each, contrast reliance on a death report alone with a document providing its own evidence. Distinguish the maternal motive from concern about consumption of family resources. For the husband’s paternal sister by another mother only the second suggested ground remains. Count a paternal sister separately only if the existing category does not cover her. The following discussion of Rabbi Yehuda’s additional cases is independent of this proposed regrouping. -/
namespace Talmud.FiveWomenAndAQuestionOfClassification
open Catalog

def paragraph8 : List String := ["מתני׳", "הכל", "נאמנין", "להעידה", "חוץ", "מחמותה", "ובת", "חמותה", "וצרתה", "ויבמתה", "ובת", "בעלה"]
def paragraph9 : List String := ["מה", "בין", "גט", "למיתה", "שהכתב", "מוכיח:"]
def paragraph10 : List String := ["גמ׳", "איבעיא", "להו", "בת", "חמיה", "מהו", "טעמא", "דבת", "חמותה", "משום", "דאיכא", "אימא", "דסניא", "לה", "היא", "נמי", "סניא", "לה", "והכא", "ליכא", "אימא", "דסניא", "לה"]
def paragraph11 : List String := ["או", "דלמא", "טעמא", "דבת", "חמותה", "דאמרה", "קאכלה", "לגירסנא", "דאימא", "הכא", "נמי", "קאמרה", "אכלה", "לגירסנא", "דבי", "נשאי"]
def paragraph12 : List String := ["תא", "שמע", "הכל", "נאמנין", "להעידה", "חוץ", "מחמש", "נשים", "ואם", "איתא", "שית", "הויין", "דלמא", "טעמא", "דבת", "חמותה", "דאמרה", "קאכלה", "לגירסנא", "דבי", "נשאי", "לא", "שנא", "בת", "חמותה", "ולא", "שנא", "בת", "חמיה"]
def context117ap13 : List String := ["והאנן", "תנן", "חוץ", "משבע", "נשים", "ההיא", "ר'", "יהודה", "היא", "דתנן", "רבי", "יהודה", "מוסיף", "אף", "אשת", "אב", "והכלה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def roles := ["חמותה","בת חמותה","צרתה","יבמתה","בת בעלה"]
def reliable (writing suspect : Bool) := writing || !suspect
def familyGround (sharedMother familyLoss : Bool) := sharedMother || familyLoss

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context117ap13.drop 10).take 3 = ["רבי", "יהודה", "מוסיף"]) else
  false

theorem independentWriting :
    ((words.drop 4).take 8 = ["חוץ", "מחמותה", "ובת", "חמותה", "וצרתה", "ויבמתה", "ובת", "בעלה"] ∧
     (words.drop 16).take 2 = ["שהכתב", "מוכיח:"]) ∧
    (roles.length = 5 ∧ roles.Nodup ∧ reliable true true ≠ reliable false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem daughterOfTheFather (loss : Bool) :
    ((words.drop 21).take 3 = ["בת", "חמיה", "מהו"] ∧
     (words.drop 53).take 4 = ["אכלה", "לגירסנא", "דבי", "נשאי"]) ∧
    (familyGround false loss ≠ familyGround true loss ↔ loss = false) := by
  refine ⟨by decide, ?_⟩
  cases loss <;> decide

theorem countingByRoles (grouped : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 62).take 7 = ["חוץ", "מחמש", "נשים", "ואם", "איתא", "שית", "הויין"]) ∧
    (roles.length + (if grouped then 0 else 1) = 5 ↔ grouped = true) := by
  refine ⟨by decide, ?_⟩
  cases grouped <;> decide

end Talmud.FiveWomenAndAQuestionOfClassification
