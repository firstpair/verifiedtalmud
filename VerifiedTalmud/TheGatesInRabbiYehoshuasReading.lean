import VerifiedTalmud.Catalog
/-! 10a:22. Contrast the spatial sense of the verse with the question posed by Rabbi Yehoshua ben Levi. Test the components of the interpretation without making a general causal claim about outcomes. -/
namespace Talmud.TheGatesInRabbiYehoshuasReading
open Catalog

def words : List String := ["א\"ר", "יהושע", "בן", "לוי", "מאי", "דכתיב", "(תהלים", "קכב,", "ב)", "עומדות", "היו", "רגלינו", "בשעריך", "ירושלם", "מי", "גרם", "לרגלינו", "שיעמדו", "במלחמה", "שערי", "ירושלם", "שהיו", "עוסקים", "בתורה"]

inductive Role where | location | reason deriving DecidableEq
abbrev gates (homily : Bool) := if homily then Role.reason else Role.location
abbrev explanation (homily study : Bool) := gates homily == .reason && study

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 5 = ["עומדות", "היו", "רגלינו", "בשעריך", "ירושלם"] ∧
     (words.drop 14).take 5 = ["מי", "גרם", "לרגלינו", "שיעמדו", "במלחמה"]) ∧
    (gates h ≠ .location ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 19).take 5 = ["שערי", "ירושלם", "שהיו", "עוסקים", "בתורה"]) ∧
    (explanation h true ≠ explanation h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheGatesInRabbiYehoshuasReading
