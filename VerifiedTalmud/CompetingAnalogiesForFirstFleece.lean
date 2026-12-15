import VerifiedTalmud.Catalog
/-! 136b:18–23. Hold unrelated conditions fixed. Compare transfer of the tithe exclusion with transfer of firstborn inclusion. Count each listed resemblance once by phrase group. This arithmetic does not assign legal weight. -/
namespace Talmud.CompetingAnalogiesForFirstFleece
open Catalog

def paragraph18 : List String := ["והתם", "מנלן", "דכתיב", "(ויקרא", "כז,", "לב)", "כל", "אשר", "יעבור", "תחת", "השבט", "פרט", "לטרפה", "שאינה", "עוברת", "ולילף", "צאן", "צאן", "מבכור", "מה", "בכור", "אפי'", "טרפה", "אף", "ראשית", "הגז", "אפי'", "טרפה"]
def paragraph19 : List String := ["מסתברא", "ממעשר", "הוה", "ליה", "למילף", "שכן", "זכרים", "טמאין"]
def paragraph20 : List String := ["במרובין", "מרחם"]
def paragraph21 : List String := ["אדם", "פשוט", "לפני", "הדבור"]
def paragraph22 : List String := ["אדרבה", "מבכור", "הוה", "ליה", "למילף", "שכן", "יתום", "שלקחו"]
def paragraph23 : List String := ["בשותפות", "נתנו", "בפני", "כהן"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23
abbrev includedBy (tithe tereifa : Bool) := !tithe || !tereifa
abbrev titheSimilarities := 2 + 2 + 3
abbrev firstbornSimilarities := 2 + 4

theorem textualCase (t : Bool) :
    ((words.drop 11).take 4 = ["פרט", "לטרפה", "שאינה", "עוברת"] ∧
     (words.drop 19).take 9 = ["מה", "בכור", "אפי'", "טרפה", "אף", "ראשית", "הגז", "אפי'", "טרפה"]) ∧
    (includedBy true t ≠ includedBy false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (n : Nat) :
    ((words.drop 33).take 3 = ["שכן", "זכרים", "טמאין"] ∧
     (words.drop 36).take 2 = ["במרובין", "מרחם"] ∧
     (words.drop 38).take 4 = ["אדם", "פשוט", "לפני", "הדבור"] ∧
     (words.drop 47).take 3 = ["שכן", "יתום", "שלקחו"] ∧
     (words.drop 50).take 4 = ["בשותפות", "נתנו", "בפני", "כהן"]) ∧
    (titheSimilarities ≤ firstbornSimilarities + n ↔ 1 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold titheSimilarities firstbornSimilarities
  omega

end Talmud.CompetingAnalogiesForFirstFleece
