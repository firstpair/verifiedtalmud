import VerifiedTalmud.Catalog
/-! 45a:3. For Abaye’s argument the Sages accept the overlap in a mitzvah case. Comparing that restricted use with unrestricted reliance isolates voluntary travel with overlap. Under the rule Abaye reports to Rabba bar bar Ḥana, changing only the overlap changes the shared inference exactly for a mitzvah journey. -/
namespace Talmud.AbayeAndOverlappingLimits
open Catalog

def words : List String := ["א\"ל", "רבה", "בר", "בר", "חנה", "לאביי", "ומדר\"א", "קמותבת", "ליה", "למר", "אמר", "ליה", "אין", "דשמיע", "לי", "מיניה", "דמר", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דר\"א", "אלא", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "מודו", "ליה:"]

def rely (mitzvah overlap : Bool) := mitzvah && overlap

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (m o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 24).take 8 = ["אלא", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "מודו", "ליה:"]) ∧
    (rely m o ≠ o ↔ m = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 13).take 4 = ["דשמיע", "לי", "מיניה", "דמר"] ∧
     (words.drop 27).take 5 = ["אבל", "לדבר", "מצוה", "מודו", "ליה:"]) ∧
    (rely m true ≠ rely m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AbayeAndOverlappingLimits
