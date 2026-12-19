import VerifiedTalmud.Catalog
/-! 89b:30–31. The Gemara proposes a parallel between two disputes. The predicates distinguish disqualification from misuse liability. -/
namespace Talmud.FleshBeforeItsTime
open Catalog

def paragraph30 : List String := ["הוא", "הדין", "דבאימורין", "נמי", "פליגי", "והא", "דקא", "מיפלגי", "בבשר", "להודיעך", "כחו", "דר\"ל", "דאפילו", "בשר", "דסופה", "לצאת", "אמר", "עדיין", "לא", "הגיע", "זמנו", "לצאת"]
def paragraph31 : List String := ["לימא", "כתנאי", "אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים", "ר\"א", "אומר", "אין", "מועלין", "בהן"]

def words : List String := paragraph30 ++ paragraph31
def premature (hasLeft timeArrived : Bool) := hasLeft && !timeArrived
def excludedFromMisuse (lesser leftBefore : Bool) := lesser && leftBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 1 = ["דר\"ל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 31).take 2 = ["ר\"א", "אומר"]) else
  false

theorem textualCase (timeArrived : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 10 = ["דאפילו", "בשר", "דסופה", "לצאת", "אמר", "עדיין", "לא", "הגיע", "זמנו", "לצאת"]) ∧
    (premature true timeArrived = true ↔ timeArrived = false) := by
  refine ⟨by decide, ?_⟩
  cases timeArrived <;> decide

theorem consequence (early : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 12 = ["אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים", "ר\"א", "אומר", "אין", "מועלין", "בהן"]) ∧
    (excludedFromMisuse true early = true ↔ early = true) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

end Talmud.FleshBeforeItsTime
