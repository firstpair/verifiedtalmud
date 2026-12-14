import VerifiedTalmud.Catalog
/-! 40a:12–13. The first flag marks a judge who argued for acquittal; the second marks a switch to conviction, which is not allowed. A conviction needs a majority of two, so twelve to eleven does not convict and the court adds judges two at a time up to seventy-one. -/
namespace Talmud.ArguingForAcquittalAndAddingJudges
open Catalog

def paragraph12 : List String := ["המזכה", "אומר", "אני", "מזכה", "ומזכה", "אני", "במקומי", "והמחייב", "אומר", "אני", "מחייב", "ומחייב", "אני", "במקומי", "המלמד", "חובה", "מלמד", "זכות", "אבל", "המלמד", "זכות", "אינו", "יכול", "לחזור", "וללמד", "חובה", "טעו", "בדבר", "שני", "סופרי", "הדיינין", "מזכירין", "אותו", "אם", "מצאו", "לו", "זכות", "פטרוהו", "ואם", "לאו", "עומדים", "למנין", "שנים", "עשר", "מזכין", "ואחד", "עשר", "מחייבין", "זכאי"]
def paragraph13 : List String := ["שנים", "עשר", "מחייבין", "ואחד", "עשר", "מזכין", "ואפילו", "אחד", "עשר", "מזכין", "ואחד", "עשר", "מחייבין", "ואחד", "אומר", "איני", "יודע", "ואפילו", "עשרים", "ושנים", "מזכין", "או", "מחייבין", "ואחד", "אומר", "איני", "יודע", "יוסיפו", "הדיינין", "וכמה", "מוסיפין", "שנים", "שנים", "עד", "שבעים", "ואחד"]

def words : List String := paragraph12 ++ paragraph13
abbrev canSwitch (fromAcquittal toGuilt : Bool) : Bool := !(fromAcquittal && toGuilt)
abbrev convicts (guilty acquit : Nat) : Bool := decide (guilty ≥ acquit + 2)
abbrev nextCourt (judges : Nat) : Nat := min (judges + 2) 71

theorem textualCase (g : Bool) :
    ((words.drop 14).take 4 = ["המלמד", "חובה", "מלמד", "זכות"]) ∧
    (canSwitch true g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 49).take 6 = ["שנים", "עשר", "מחייבין", "ואחד", "עשר", "מזכין"]) ∧
    (convicts 12 11 = false ∧ convicts 13 10 = true ∧ nextCourt 23 = 25 ∧ nextCourt 71 = 71) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArguingForAcquittalAndAddingJudges
