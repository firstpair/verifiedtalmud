import VerifiedTalmud.Catalog
/-! 37a:12–13. A true flag means he should have noted who gave which sum, as when the deposits came in two bundles. Each of two people receives one maneh, counted here as a hundred. -/
namespace Talmud.TwoBundlesOneBundle
open Catalog

def paragraph12 : List String := ["אמר", "רבא", "רישא", "נעשה", "כמי", "שהפקידו", "לו", "בשני", "כריכות", "דהוה", "ליה", "למידק", "סיפא", "נעשה", "כמי", "שהפקידו", "לו", "בכרך", "אחד", "דלא", "הוה", "ליה", "למידק", "כגון", "דאפקידו", "תרוייהו", "בהדי", "הדדי", "בחד", "זימנא", "דאמר", "להו", "אנת", "גופייכו", "לא", "קפדיתו", "אהדדי", "אנא", "קפידנא"]
def paragraph13 : List String := ["ורמי", "גזל", "אגזל", "קתני", "הכא", "אמר", "לשנים", "גזלתי", "לאחד", "מכם", "מנה", "ואיני", "יודע", "איזה", "מכם", "או", "אביו", "של", "אחד", "מכם", "הפקיד", "לי", "מנה", "ואיני", "יודע", "איזהו", "נותן", "לזה", "מנה", "ולזה", "מנה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mustPayBoth (shouldHaveNoted : Bool) := shouldHaveNoted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["בשני", "כריכות", "דהוה", "ליה", "למידק"] ∧
     (words.drop 17).take 6 = ["בכרך", "אחד", "דלא", "הוה", "ליה", "למידק"]) ∧
    (mustPayBoth n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (m t : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 4 = ["גזלתי", "לאחד", "מכם", "מנה"] ∧
     (words.drop 65).take 5 = ["נותן", "לזה", "מנה", "ולזה", "מנה"]) ∧
    (m = 100 → t = m + m → t = 200 ∧ t - m = m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoBundlesOneBundle
