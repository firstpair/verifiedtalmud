import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 90b:14. Take the reported three hundred priests as the total for a hypothetical division into three equal teams. The text does not describe their organization. Assume all three hundred must be assigned once. With fewer than one hundred per team, three teams cannot suffice. -/
namespace Talmud.GoldenVineWorkforce
open Catalog

def words : List String := ["גפן", "דתנן", "גפן", "של", "זהב", "היתה", "עומדת", "על", "פתחו", "של", "היכל", "ומודלה", "על", "גבי", "כלונסות", "וכל", "מי", "שהיה", "מתנדב", "גרגיר", "או", "אשכול", "מביא", "ותולה", "בה", "אמר", "רבי", "אלעזר", "ברבי", "צדוק", "מעשה", "היה", "ונמנו", "עליה", "שלש", "מאות", "כהנים", "לפנותה"]


def participant (p : Person) : Bool :=
  if p = «elazar-ben-tzadok-unspecified» then decide ((words.drop 26).take 4 = ["רבי", "אלעזר", "ברבי", "צדוק"]) else
  false

theorem textualCase (n : Nat) :
    (participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 34).take 4 = ["שלש", "מאות", "כהנים", "לפנותה"]) ∧
    (3*n = 300 → n = 100)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 32).take 5 = ["ונמנו", "עליה", "שלש", "מאות", "כהנים"]) ∧
    (a < 100 → b < 100 → c < 100 → a+b+c < 300)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GoldenVineWorkforce
