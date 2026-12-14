import VerifiedTalmud.Catalog
/-! 108a:18–20. The first flag marks offering up as against slaughter. The second marks two people acting together. Rabbi Shimon, abbreviated here, counts each offering up. Rabbi Yosei counts one. -/
namespace Talmud.SlaughterAndOfferingUpCompared
open Catalog

def paragraph18 : List String := ["חומר", "בשחיטה", "שהשוחט", "להדיוט", "חייב", "והמעלה", "להדיוט", "פטור", "חומר", "בעלייה", "שנים", "שאחזו", "בסכין", "ושחטו", "פטורים", "אחזו", "באבר", "והעלו", "חייבין"]
def paragraph19 : List String := ["העלה", "חזר", "והעלה", "וחזר", "והעלה", "חייב", "על", "כל", "עלייה", "דברי", "ר\"ש", "ר'", "יוסי", "אומר", "אינו", "חייב", "אלא", "אחת"]
def paragraph20 : List String := ["ואינו", "חייב", "עד", "שיעלה", "לראש", "המזבח", "ר\"ש", "אומר", "אפילו", "העלה", "על", "הסלע", "או", "על", "האבן", "חייב:"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev liable (offeringUp two : Bool) := offeringUp || !two

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 31).take 3 = ["יוסי", "אומר", "אינו"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 9 = ["שנים", "שאחזו", "בסכין", "ושחטו", "פטורים", "אחזו", "באבר", "והעלו", "חייבין"]) ∧
    (liable o true = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n shimon yose : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 4 = ["אינו", "חייב", "אלא", "אחת"]) ∧
    (n = 3 → shimon = n → yose = 1 → shimon = 3 * yose) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SlaughterAndOfferingUpCompared
