import VerifiedTalmud.Catalog
/-! 9a:8–9. Grant the contrast between the seventh and eighth days relative to their predecessors. The stated objection requires a term that is not free for analogy. Under the suggested meaning of assembly, compare the two formulations with and without an independent prohibition. -/
namespace Talmud.TheRedundantAssemblyTerm
open Catalog

def paragraph8 : List String := ["מופנה", "דאי", "לאו", "מופנה", "איכא", "למיפרך", "מה", "לשביעי", "של", "פסח", "שכן", "אינו", "חלוק", "משלפניו", "תאמר", "בשמיני", "של", "חג", "שחלוק", "משלפניו"]
def paragraph9 : List String := ["לאיי", "אפנויי", "מופנה", "מכדי", "מאי", "עצרת", "עצור", "בעשיית", "מלאכה", "הכתיב", "(דברים", "טז,", "ח)", "לא", "תעשה", "מלאכה", "עצרת", "דכתב", "רחמנא", "למה", "לי", "אלא", "שמע", "מינה", "לאפנויי"]

def words : List String := paragraph8 ++ paragraph9
abbrev exposed1383 (free differs : Bool) := !free && differs
abbrev labor1383 (explicitBan assembly : Bool) := explicitBan || assembly

theorem textualCase (f : Bool) :
    ((words.drop 1).take 5 = ["דאי", "לאו", "מופנה", "איכא", "למיפרך"]) ∧
    (exposed1383 f true = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    ((words.drop 33).take 8 = ["לא", "תעשה", "מלאכה", "עצרת", "דכתב", "רחמנא", "למה", "לי"]) ∧
    (labor1383 e true = labor1383 e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheRedundantAssemblyTerm
