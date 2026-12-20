import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 97b:2, 97b:3, 97b:4, 97b:5, 97b:6, 97b:7, 97b:8. Record just the parents needed to test each riddle. A shared parent suffices for siblings. Here the speaker and the child share the elder, and the speaker is also a parent of the child. Let the intervening child of the elder be the speaker’s mother. A shared father makes that mother and the youngest child siblings. Take the intermediate parent to be male here. The parent graph is unchanged. The older sibling of the carried child is the speaker’s parent, while the speaker is no longer the child’s sibling. Focus on parentage. The speaker and her father share a mother. One representative of her children and her father share the elder as father. No marital status is inferred from this graph. The speaker shares the older mother with the child’s father and both parents with the child’s mother. She shares the father with the child. Use Reuven, Shimon and Levi as the three brothers in this example. The two mothers are Reuven’s daughters. Shimon and Levi have sons, one the speaker and one the child’s father. A pair of sibling parents witnesses each cousin relation. For these transition cases, take shared paternal status and both conceptions after the transition as necessary conditions. Birth after the transition alone does not supply the second condition. -/
namespace Talmud.KinshipRiddlesAndThreeCousins
open Catalog

def paragraph2 : List String := ["אח", "הוא", "וברי", "הוא", "אחתיה", "אנא", "דהאי", "דדרינא", "אכתפאי", "משכחת", "לה", "בעובד", "כוכבים", "הבא", "על", "בתו"]
def paragraph3 : List String := ["שלמא", "לך", "ברי", "בת", "אחתיך", "אנא", "משכחת", "לה", "בעובד", "כוכבים", "הבא", "על", "בת", "בתו"]
def paragraph4 : List String := ["דלאי", "דדלו", "דוולא", "ליפול", "בכו", "סתר", "פתר", "דהאי", "דדרינא", "הוא", "בר", "ואנא", "ברת", "אחוה", "משכחת", "לה", "בעובד", "כוכבים", "הבא", "על", "בת", "בנו"]
def paragraph5 : List String := ["בייא", "בייא", "מאח", "והוא", "אב", "והוא", "בעל", "והוא", "בר", "בעל", "והוא", "בעלה", "דאם", "ואנא", "ברתה", "דאיתתיה", "ולא", "יהיב", "פיתא", "לאחוה", "יתמי", "בני", "ברתיה", "משכחת", "לה", "בעובד", "כוכבים", "הבא", "על", "אמו", "והוליד", "ממנה", "בת", "וחזר", "ובא", "על", "אותה", "בת", "וחזר", "זקן", "ובא", "עליה", "והוליד", "ממנה", "בנים"]
def paragraph6 : List String := ["אנא", "ואת", "אחי", "אנא", "ואבוך", "אחי", "אנא", "ואמך", "אחי", "משכחת", "לה", "בעובד", "כוכבים", "הבא", "על", "אמו", "והוליד", "ממנה", "שתי", "בנות", "וחזר", "ובא", "על", "אחת", "מהן", "והוליד", "ממנה", "בן", "וקריא", "ליה", "אחתיה", "דאימא", "וקאמרה", "ליה", "הכי"]
def paragraph7 : List String := ["אנא", "ואת", "בני", "אחי", "אנא", "ואבוך", "בני", "אחי", "אנא", "ואמך", "בני", "אחי", "הא", "בהיתירא", "נמי", "משכחת", "לה", "כגון", "ראובן", "שיש", "לו", "שתי", "בנות", "ואתא", "שמעון", "ונסב", "חדא", "מינייהו", "ואתא", "בר", "לוי", "ונסב", "חד", "מינייהו", "וקאמר", "ליה", "בריה", "דשמעון", "לבר", "בריה", "דלוי:"]
def paragraph8 : List String := ["מתני׳", "הגיורת", "שנתגיירו", "בניה", "עמה", "לא", "חולצין", "ולא", "מייבמין", "אפילו", "הורתו", "של", "ראשון", "שלא", "בקדושה", "ולידתו", "בקדושה", "והשני", "הורתו", "ולידתו", "בקדושה", "וכן", "שפחה", "שנשתחררו", "בניה", "עמה:"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

inductive Member where
  | elder | parent | middle | speaker | child | mother | aunt | son | ancestor
  | named (person : Person)
  deriving DecidableEq
abbrev Parents := Member → List Member
def bornTo (p : Parents) (x y : Member) := (p x).contains y
def siblings (p : Parents) (x y : Member) :=
  decide (x ≠ y) && (p x).any (fun a => bornTo p y a)
def cousins (p : Parents) (x y : Member) :=
  decide (x ≠ y) && (p x).any (fun a => (p y).any (siblings p a))
def simpleTree (throughMiddle : Bool) : Parents
  | .child => [.speaker, .elder]
  | .speaker => if throughMiddle then [.middle] else [.elder]
  | .middle => [.elder]
  | _ => []
def olderTree : Parents
  | .parent => [.elder, .mother]
  | .speaker => [.parent, .mother]
  | .child => [.speaker, .elder]
  | _ => []
def sisters : Parents
  | .parent => [.mother]
  | .speaker | .aunt => [.parent, .mother]
  | .child => [.aunt, .parent]
  | _ => []
def brothers (reuv shim lev : Person) : Parents
  | .named who => if [reuv, shim, lev].contains who then [.ancestor] else []
  | .mother | .aunt => [.named reuv]
  | .son => [.named lev]
  | .speaker => [.named shim, .aunt]
  | .child => [.son, .mother]
  | _ => []
def threeCousins (a b c : Person) :=
  let p := brothers a b c
  cousins p .speaker .child && cousins p .speaker .son && cousins p .speaker .mother
def sharedBond (bothConceivedAfter sameFather : Bool) :=
  bothConceivedAfter && sameFather

def inPassage (p : Person) : Bool :=
  if p = «reuv-example-yevamot» then decide ((words.drop 150).take 1 = ["ראובן"]) else
  if p = «shimon-example-yevamot» then decide ((words.drop 156).take 1 = ["שמעון"]) else
  if p = «levi-example-yevamot» then decide ((words.drop 162).take 1 = ["לוי"]) else
  false

theorem parentAndSibling :
    ((words.drop 0).take 4 = ["אח", "הוא", "וברי", "הוא"]) ∧
    (bornTo (simpleTree false) .child .speaker = true ∧ siblings (simpleTree false) .speaker .child = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem throughASister :
    ((words.drop 16).take 6 = ["שלמא", "לך", "ברי", "בת", "אחתיך", "אנא"]) ∧
    (bornTo (simpleTree true) .speaker .middle = true ∧ siblings (simpleTree true) .middle .child = true ∧ bornTo (simpleTree true) .child .speaker = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem throughABrother :
    ((words.drop 39).take 5 = ["הוא", "בר", "ואנא", "ברת", "אחוה"]) ∧
    (siblings (simpleTree true) .child .middle = true ∧ bornTo (simpleTree true) .speaker .middle = true ∧ siblings (simpleTree true) .speaker .child = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoGenerationsOfSiblings :
    ((words.drop 54).take 3 = ["מאח", "והוא", "אב"] ∧
     (words.drop 71).take 4 = ["לאחוה", "יתמי", "בני", "ברתיה"]) ∧
    (siblings olderTree .speaker .parent = true ∧ bornTo olderTree .speaker .parent = true ∧ siblings olderTree .child .parent = true ∧ bornTo olderTree .child .speaker = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem threeSiblingLinks :
    ((words.drop 97).take 9 = ["אנא", "ואת", "אחי", "אנא", "ואבוך", "אחי", "אנא", "ואמך", "אחי"]) ∧
    (siblings sisters .speaker .child = true ∧ siblings sisters .speaker .parent = true ∧ siblings sisters .speaker .aunt = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem threeCousinLinks :
    (inPassage «reuv-example-yevamot» = true ∧
     inPassage «shimon-example-yevamot» = true ∧
     inPassage «levi-example-yevamot» = true ∧
     (words.drop 132).take 12 = ["אנא", "ואת", "בני", "אחי", "אנא", "ואבוך", "בני", "אחי", "אנא", "ואמך", "בני", "אחי"]) ∧
    (threeCousins «reuv-example-yevamot» «shimon-example-yevamot» «levi-example-yevamot» = true ∧ siblings (brothers «reuv-example-yevamot» «shimon-example-yevamot» «levi-example-yevamot») .speaker .child = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem legalBond (same : Bool) :
    ((words.drop 182).take 8 = ["אפילו", "הורתו", "של", "ראשון", "שלא", "בקדושה", "ולידתו", "בקדושה"]) ∧
    (sharedBond false same = false ∧ (sharedBond true same ≠ sharedBond false same ↔ same = true)) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

end Talmud.KinshipRiddlesAndThreeCousins
