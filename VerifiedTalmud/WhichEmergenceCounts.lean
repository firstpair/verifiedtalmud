import VerifiedTalmud.Catalog
/-! 70a:15–16. In Rava’s cases assume the alleged barrier must operate before a qualifying emergence. If the head has already emerged, later wrapping cannot introduce that doubt. This isolates the timing condition, leaving the barrier question open. Assume the initial exit was wholly mediated. The clarification adds return, release and a later independent emergence. None of these alone supplies the proposed case. Whether that exit counts is unresolved. -/
namespace Talmud.WhichEmergenceCounts
open Catalog

def paragraph15 : List String := ["כרכתו", "ואחזתו", "והוציאתו", "מהו", "היכי", "דמי", "אי", "דנפק", "דרך", "רישיה", "פטרתיה", "אלא", "דנפק", "דרך", "מרגלותיו"]
def paragraph16 : List String := ["בלעתהו", "חולדה", "והוציאתו", "מהו", "הוציאתו", "הא", "אפיקתיה", "אלא", "בלעתו", "והוציאתו", "והכניסתו", "והקיאתו", "ויצא", "מאליו", "מהו"]
def context70ap13 : List String := ["בעי", "רבא", "כרכו", "בסיב", "מהו", "בטליתו", "מהו"]
def context70ap14 : List String := ["בשליתו", "מהו", "בשליתו", "אורחיה", "הוא", "אלא", "בשליא", "אחרת", "מהו"]
def context70ap17 : List String := ["הדביק", "שני", "רחמים", "ויצא", "מזה", "ונכנס", "לזה", "מהו", "דידיה", "פטר", "דלאו", "דידיה", "לא", "פטר", "או", "דלמא", "דלאו", "דידיה", "נמי", "פטר", "תיקו"]
def words : List String := paragraph15 ++ paragraph16

def openIssue (headAlready wrapped : Bool) := wrapped && !headAlready
def candidate (back released independentExit : Bool) := back && released && independentExit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context70ap13.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem timing (already wrapped : Bool) :
    (inPassage «rava» = true ∧
     (context70ap14.drop 6).take 3 = ["בשליא", "אחרת", "מהו"] ∧
     (words.drop 6).take 9 = ["אי", "דנפק", "דרך", "רישיה", "פטרתיה", "אלא", "דנפק", "דרך", "מרגלותיו"]) ∧
    ((openIssue already true ≠ openIssue already false ↔ already = false) ∧ openIssue true wrapped = false) := by
  refine ⟨by decide, ?_⟩
  cases already <;> cases wrapped <;> decide

theorem secondExit (back released exits : Bool) :
    (inPassage «rava» = true ∧
     (context70ap17.drop 20).take 1 = ["תיקו"] ∧
     (words.drop 23).take 7 = ["בלעתו", "והוציאתו", "והכניסתו", "והקיאתו", "ויצא", "מאליו", "מהו"]) ∧
    (candidate back released exits = true ↔ back = true ∧ released = true ∧ exits = true) := by
  refine ⟨by decide, ?_⟩
  cases back <;> cases released <;> cases exits <;> decide

end Talmud.WhichEmergenceCounts
