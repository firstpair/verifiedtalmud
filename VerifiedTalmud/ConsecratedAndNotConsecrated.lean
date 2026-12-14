import VerifiedTalmud.Catalog
/-! 12b:6. The flags mark a ban on benefit and liability for misuse. Benefit is forbidden but there is no misuse, and the proceeds go to the Temple chamber. The flags mark a ban on benefit and liability for misuse. Rabbi Elazar: wherever an item is consecrated and not consecrated, its proceeds go to the chamber; the model marks such an item by the two flags differing. -/
namespace Talmud.ConsecratedAndNotConsecrated
open Catalog

def words : List String := ["הא", "קתני", "לא", "נהנין", "ולא", "מועלין", "ודמיו", "ללשכה", "מסייעא", "ליה", "לרבי", "אלעזר", "דאמר", "ר\"א", "כל", "מקום", "שאמרו", "חכמים", "קדוש", "ואינו", "קדוש", "דמיו", "יפלו", "ללשכה"]

abbrev toChamber (benefitForbidden misuseLiable : Bool) := benefitForbidden && !misuseLiable
abbrev consecratedAndNot (forbidden misuse : Bool) := forbidden != misuse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 2 = ["לרבי", "אלעזר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 6 = ["לא", "נהנין", "ולא", "מועלין", "ודמיו", "ללשכה"]) ∧
    (toChamber true false = true ∧ toChamber b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 14).take 10 = ["כל", "מקום", "שאמרו", "חכמים", "קדוש", "ואינו", "קדוש", "דמיו", "יפלו", "ללשכה"]) ∧
    (consecratedAndNot true false = true ∧ consecratedAndNot x x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ConsecratedAndNotConsecrated
