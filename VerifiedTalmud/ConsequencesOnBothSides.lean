import VerifiedTalmud.Catalog
/-! 79b:16, 79b:17, 79b:18. Given the preceding defective-document case, list settlement, profits, maintenance and worn belongings once per husband. Count the two sets separately without assigning any monetary values. Keep the return of prior receipts distinct from the claims about found objects, earnings and vows. These three categories are disjoint from the preceding four. The model does not enumerate all personal consequences. Read across the folio. Use separate codes for priestly marriage, tithe, and teruma in that order. The three origins index three different listed losses. -/
namespace Talmud.ConsequencesOnBothSides
open Catalog

def paragraph16 : List String := ["ואין", "לה", "לא", "כתובה", "ולא", "פירות", "ולא", "מזונות", "ולא", "בלאות", "לא", "על", "זה", "ולא", "על", "זה"]
def paragraph17 : List String := ["אם", "נטלה", "מזה", "ומזה", "תחזיר", "והולד", "ממזר", "מזה", "ומזה", "ולא", "זה", "וזה", "מטמאין", "לה", "ולא", "זה", "וזה", "זכאין", "לא", "במציאתה", "ולא", "במעשה", "ידיה", "ולא", "בהפרת", "נדריה"]
def paragraph18 : List String := ["היתה", "בת", "ישראל", "נפסלת", "מן", "הכהונה"]
def context79bp15 : List String := ["במזרח", "וכתב", "במערב", "במערב", "וכתב", "במזרח", "תצא", "מזה", "ומזה", "וצריכה", "גט", "מזה", "ומזה"]
def context80ap1 : List String := ["בת", "לוי", "מן", "המעשר", "בת", "כהן", "מן", "התרומה"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18

inductive Claim where
  | settlement | fruits | sustenance | wornItems | finds | earnings | vows
  deriving DecidableEq
inductive Origin where
  | israel | levite | priestly
  deriving DecidableEq
open Claim Origin
def excluded (towardHer : Bool) := if towardHer then [settlement,fruits,sustenance,wornItems] else [finds,earnings,vows]
def consequence : Origin → Nat
 | israel => 1
 | levite => 2
 | priestly => 3

theorem herClaims :
    ((context79bp15.drop 6).take 7 = ["תצא", "מזה", "ומזה", "וצריכה", "גט", "מזה", "ומזה"] ∧
     (words.drop 2).take 8 = ["לא", "כתובה", "ולא", "פירות", "ולא", "מזונות", "ולא", "בלאות"] ∧
     (words.drop 10).take 6 = ["לא", "על", "זה", "ולא", "על", "זה"]) ∧
    ((excluded true).Nodup ∧ (excluded true).length * 2 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem counterclaims (c : Claim) :
    ((context79bp15.drop 6).take 7 = ["תצא", "מזה", "ומזה", "וצריכה", "גט", "מזה", "ומזה"] ∧
     (words.drop 16).take 5 = ["אם", "נטלה", "מזה", "ומזה", "תחזיר"] ∧
     (words.drop 30).take 12 = ["ולא", "זה", "וזה", "זכאין", "לא", "במציאתה", "ולא", "במעשה", "ידיה", "ולא", "בהפרת", "נדריה"]) ∧
    ((c ∈ excluded true ↔ c ∉ excluded false) ∧ (excluded false).length = 3) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem origin (a b : Origin) :
    ((context80ap1.drop 0).take 8 = ["בת", "לוי", "מן", "המעשר", "בת", "כהן", "מן", "התרומה"] ∧
     (words.drop 42).take 6 = ["היתה", "בת", "ישראל", "נפסלת", "מן", "הכהונה"]) ∧
    ([israel,levite,priestly].map consequence = [1,2,3] ∧ (consequence a = consequence b ↔ a=b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ConsequencesOnBothSides
