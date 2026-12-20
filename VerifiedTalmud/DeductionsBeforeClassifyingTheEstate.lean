import VerifiedTalmud.Catalog
/-! 140a:5, 140a:6, 140a:7. In Rabbi Yirmeya’s questions before Rabbi Abbahu, her claim survives marriage but ends at death. Compare the two candidate survival tests without settling the dilemma. The debt survives death. In the proposed stricter test an outstanding claim fails a separate collection requirement. Neither test is asserted as the ruling. The second report begins with the creditor. For fixed amounts ultimately counted, subtracting the same claims in reverse order has the same effect even when the estate runs out. -/
namespace Talmud.DeductionsBeforeClassifyingTheEstate
open Catalog

def paragraph5 : List String := ["אם", "תמצא", "לומר", "כיון", "דאילו", "מנסבא", "לית", "לה", "השתא", "נמי", "לית", "לה", "בת", "אשתו", "מהו", "שתמעט", "בנכסים", "מי", "אמרינן", "כיון", "דכי", "מנסבא", "נמי", "אית", "לה", "וממעטא", "או", "דלמא", "כיון", "דאילו", "מתה", "לית", "לה", "ולא", "ממעטא"]
def paragraph6 : List String := ["ואם", "תמצא", "לומר", "כיון", "דאילו", "מתה", "לית", "לה", "ולא", "ממעטא", "בע\"ח", "מהו", "שימעט", "בנכסים", "מי", "אמרינן", "כיון", "דכי", "מיית", "נמי", "אית", "ליה", "ממעט", "או", "דלמא", "כיון", "דמחסרי", "גוביינא", "לא", "ממעט"]
def paragraph7 : List String := ["ואיכא", "דבעי", "לה", "לאידך", "גיסא", "בע\"ח", "מהו", "שימעט", "בנכסים"]
def context140ap4 : List String := ["יתיב", "רבי", "ירמיה", "קמיה", "דרבי", "אבהו", "וקא", "בעי", "מיניה", "אלמנתו", "מהו", "שתמעט", "בנכסים", "מי", "אמרינן", "כיון", "דאית", "לה", "מזוני", "ממעטא", "או", "דלמא", "כיון", "דאילו", "מנסבא", "לית", "לה", "השתא", "נמי", "לית", "לה"]
def context140bp1 : List String := ["בת", "אשתו", "מהו", "שתמעט", "בנכסים", "אלמנתו", "מהו", "שתמעט", "בנכסים", "אלמנתו", "ובת", "אי", "זה", "מהן", "קודמת"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7

def counts (survives requiresSurvival : Bool) := !requiresSurvival || survives
def deduct (assets claim : Nat) := assets - claim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context140ap4.drop 0).take 3 = ["יתיב", "רבי", "ירמיה"]) else
  if p = «rabbi-abahu» then decide ((context140ap4.drop 4).take 2 = ["דרבי", "אבהו"]) else
  false

theorem pledgedSupport (strict : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 12).take 5 = ["בת", "אשתו", "מהו", "שתמעט", "בנכסים"] ∧
     (words.drop 28).take 5 = ["כיון", "דאילו", "מתה", "לית", "לה"]) ∧
    ((counts true strict ≠ counts false strict ↔ strict = true)) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> decide

theorem creditor (collected : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 51).take 7 = ["כיון", "דכי", "מיית", "נמי", "אית", "ליה", "ממעט"] ∧
     (words.drop 60).take 5 = ["כיון", "דמחסרי", "גוביינא", "לא", "ממעט"]) ∧
    ((counts true true ≠ counts collected true ↔ collected = false)) := by
  refine ⟨by decide, ?_⟩
  cases collected <;> decide

theorem order (x widow stepchild debt : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (context140bp1.drop 0).take 9 = ["בת", "אשתו", "מהו", "שתמעט", "בנכסים", "אלמנתו", "מהו", "שתמעט", "בנכסים"] ∧
     (words.drop 65).take 9 = ["ואיכא", "דבעי", "לה", "לאידך", "גיסא", "בע\"ח", "מהו", "שימעט", "בנכסים"]) ∧
    (deduct (deduct (deduct x widow) stepchild) debt = deduct (deduct (deduct x debt) stepchild) widow) := by
  refine ⟨by decide, ?_⟩
  unfold deduct
  omega

end Talmud.DeductionsBeforeClassifyingTheEstate
