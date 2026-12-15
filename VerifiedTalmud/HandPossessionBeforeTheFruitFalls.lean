import VerifiedTalmud.Catalog
/-! 61a:3–4. Assume these gleaning circumstances and distinguish actual possession from protection for the sake of peace. Apply the distinction to the report at Huzal. The reference to Yoshiah identifies the local school. Leave Kahana unnumbered. -/
namespace Talmud.HandPossessionBeforeTheFruitFalls
open Catalog

def paragraph3 : List String := ["עני", "המנקף", "בראש", "הזית", "מה", "שתחתיו", "וכו':", "תנא", "אם", "ליקט", "ונתן", "ביד", "ה\"ז", "גזל", "גמור"]
def paragraph4 : List String := ["רב", "כהנא", "הוה", "קאזיל", "להוצל", "חזייה", "לההוא", "גברא", "דהוה", "שדי", "אופיי", "וקא", "נתרן", "תמרי", "אזל", "קא", "מנקיט", "ואכיל", "א\"ל", "חזי", "מר", "דבידאי", "שדיתינהו", "א\"ל", "מאתריה", "דר'", "יאשיה", "אתה", "קרי", "עליה", "(משלי", "י,", "כה)", "וצדיק", "יסוד", "עולם:"]

def words : List String := paragraph3 ++ paragraph4
abbrev fullTheft (handled taken : Bool) := handled && taken
abbrev protectedByPeace (handled taken : Bool) := !handled && taken

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 40).take 2 = ["דר'", "יאשיה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 0).take 4 = ["עני", "המנקף", "בראש", "הזית"] ∧
     (words.drop 8).take 7 = ["אם", "ליקט", "ונתן", "ביד", "ה\"ז", "גזל", "גמור"]) ∧
    (fullTheft h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 15).take 5 = ["רב", "כהנא", "הוה", "קאזיל", "להוצל"] ∧
     (words.drop 34).take 4 = ["חזי", "מר", "דבידאי", "שדיתינהו"] ∧
     (words.drop 39).take 4 = ["מאתריה", "דר'", "יאשיה", "אתה"]) ∧
    (fullTheft true t = protectedByPeace false t ∧ protectedByPeace true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HandPossessionBeforeTheFruitFalls
