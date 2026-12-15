import VerifiedTalmud.Catalog
/-! 115a:7. The first account grounds credibility in eventual discovery of a false report. Assume discoverability continues during war. The second explanation relies on independent scrutiny. The comparison does not resolve the wartime question. -/
namespace Talmud.TwoGroundsForASingleWartimeWitness
open Catalog

def words : List String := ["איבעיא", "להו", "עד", "אחד", "במלחמה", "מהו", "טעמא", "דעד", "אחד", "מהימן", "משום", "דמילתא", "דעבידא", "לאיגלויי", "הוא", "לא", "משקר", "ה\"נ", "לא", "משקר", "או", "דלמא", "טעמא", "דעד", "אחד", "משום", "דהיא", "גופא", "דייקא", "ומינסבא", "והכא", "[כיון", "דזימנין", "דסניא", "ליה]", "לא", "דייקא", "ומינסבא"]

abbrev credible68 (revelationTheory discoverable careful : Bool) := if revelationTheory then discoverable else careful

theorem textualCase (c : Bool) :
    ((words.drop 2).take 4 = ["עד", "אחד", "במלחמה", "מהו"] ∧
     (words.drop 10).take 10 = ["משום", "דמילתא", "דעבידא", "לאיגלויי", "הוא", "לא", "משקר", "ה\"נ", "לא", "משקר"]) ∧
    (credible68 true true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d c : Bool) :
    ((words.drop 20).take 10 = ["או", "דלמא", "טעמא", "דעד", "אחד", "משום", "דהיא", "גופא", "דייקא", "ומינסבא"] ∧
     (words.drop 35).take 3 = ["לא", "דייקא", "ומינסבא"]) ∧
    ((credible68 true d c ≠ credible68 false d c) ↔ d ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.TwoGroundsForASingleWartimeWitness
