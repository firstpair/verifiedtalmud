import VerifiedTalmud.Catalog
/-! 3a:18–19. Each affirmation is anchored by today, with distinct verb forms marking the reversal. The two clauses differ in their opening pronouns and verb forms but close with exactly the same description of uniqueness. -/
namespace Talmud.ReciprocalAffirmationInTheTwoVerses
open Catalog

def paragraph18 : List String := ["ועוד", "דרש", "(דברים", "כו,", "יז)", "את", "ה'", "האמרת", "היום", "וה'", "האמירך", "היום"]
def paragraph19 : List String := ["אמר", "להם", "הקב\"ה", "לישראל", "אתם", "עשיתוני", "חטיבה", "אחת", "בעולם", "ואני", "אעשה", "אתכם", "חטיבה", "אחת", "בעולם", "אתם", "עשיתוני", "חטיבה", "אחת", "בעולם", "דכתיב", "(דברים", "ו,", "ד)", "שמע", "ישראל", "ה'", "אלהינו", "ה'", "אחד", "ואני", "אעשה", "אתכם", "חטיבה", "אחת", "בעולם", "שנאמר"]

def words : List String := paragraph18 ++ paragraph19
abbrev answer153 := (paragraph19.drop 4).take 11
abbrev phrase153 := ["חטיבה","אחת","בעולם"]

theorem textualCase  :
    ((words.drop 7).take 2 = ["האמרת", "היום"] ∧
     (words.drop 10).take 2 = ["האמירך", "היום"]) ∧
    ((paragraph18.filter (· == "היום")).length = 2 ∧ paragraph18[7]? = some "האמרת" ∧ paragraph18[10]? = some "האמירך") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["אתם", "עשיתוני", "חטיבה", "אחת", "בעולם"] ∧
     (words.drop 21).take 6 = ["ואני", "אעשה", "אתכם", "חטיבה", "אחת", "בעולם"]) ∧
    ((answer153.drop 2).take 3 = phrase153 ∧ answer153.drop 8 = phrase153) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReciprocalAffirmationInTheTwoVerses
