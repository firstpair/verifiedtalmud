import VerifiedTalmud.Catalog
/-! 15b:29. The first flag marks reciting Shema, the second enunciating its letters precisely; both are required. Each “do not read … but …” counts one rereading: one for “scatters” as “enunciates”, one for Zalmon as the shadow of death. -/
namespace Talmud.PunctiliousShemaCoolsGehenna
open Catalog

def words : List String := ["א\"ר", "חמא", "ברבי", "חנינא", "כל", "הקורא", "ק\"ש", "ומדקדק", "באותיותיה", "מצננין", "לו", "גיהנם", "שנאמר", "(תהלים", "סח,", "טו)", "בפרש", "שדי", "מלכים", "בה", "תשלג", "בצלמון", "אל", "תקרי", "בפרש", "אלא", "בפרש", "אל", "תקרי", "בצלמון", "אלא", "בצלמות:"]

abbrev gehennaCooled (recites punctilious : Bool) := recites && punctilious
abbrev rereadings (first second : Nat) : Nat := first + second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 3 = ["חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 7).take 5 = ["ומדקדק", "באותיותיה", "מצננין", "לו", "גיהנם"]) ∧
    (gehennaCooled true true = true ∧ gehennaCooled true false = false ∧ gehennaCooled false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 22).take 8 = ["אל", "תקרי", "בפרש", "אלא", "בפרש", "אל", "תקרי", "בצלמון"]) ∧
    (a = 1 → b = 1 → rereadings a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold rereadings
  omega

end Talmud.PunctiliousShemaCoolsGehenna
