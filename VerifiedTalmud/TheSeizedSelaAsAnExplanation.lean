import VerifiedTalmud.Catalog
/-! 52a:11. The question reads the opening as covering theft from anyone. The reply treats the seized coin as an explanation of a narrower case involving her own property. The two scopes disagree only for a third party’s property. The next side distinguishes prior arrangement, which supports an inference of waiver in this example. For her property the result turns on that second premise. No general validation of stolen payment is inferred. -/
namespace Talmud.TheSeizedSelaAsAnExplanation
open Catalog

def words : List String := ["הא", "מדקתני", "סיפא", "או", "שחטף", "סלע", "משלה", "מכלל", "דרישא", "בגזל", "דעלמא", "עסקינן", "פירושי", "קא", "מפרש", "קידשה", "בגזל", "בחמס", "ובגניבה", "כיצד", "כגון", "שחטף", "סלע", "מידה", "וקדשה", "בו"]
def context52ap10 : List String := ["מיתיבי", "קידשה", "בגזל", "בחמס", "ובגניבה", "או", "שחטף", "סלע", "מידה", "וקדשה", "מקודשת", "התם", "בגזל", "דידה"]
def context52bp1 : List String := ["והא", "מתניתין", "דגזל", "דידה", "וקאמר", "רב", "אינה", "מקודשת", "לא", "קשיא", "הא", "דשדיך", "הא", "דלא", "שדיך"]


def scope (exampleOnly hers : Bool) := !exampleOnly || hers
def qualifies (hers prior : Bool) := scope true hers && prior

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context52bp1.drop 4).take 2 = ["וקאמר", "רב"]) else
  false

theorem illustration (h : Bool) :
    ((context52ap10.drop 11).take 3 = ["התם", "בגזל", "דידה"] ∧
     (words.drop 7).take 5 = ["מכלל", "דרישא", "בגזל", "דעלמא", "עסקינן"] ∧
     (words.drop 12).take 3 = ["פירושי", "קא", "מפרש"] ∧
     (words.drop 20).take 6 = ["כגון", "שחטף", "סלע", "מידה", "וקדשה", "בו"]) ∧
    (scope false h ≠ scope true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem arrangement (h : Bool) :
    (inPassage «rav» = true ∧
     (context52bp1.drop 8).take 7 = ["לא", "קשיא", "הא", "דשדיך", "הא", "דלא", "שדיך"] ∧
     (words.drop 3).take 4 = ["או", "שחטף", "סלע", "משלה"]) ∧
    (qualifies h true ≠ qualifies h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheSeizedSelaAsAnExplanation
