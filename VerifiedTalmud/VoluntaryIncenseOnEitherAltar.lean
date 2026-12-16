import VerifiedTalmud.Catalog
/-! 50b:1–2. The plural prohibition extends the inner altar exclusion to the community as well as an individual. The closing instruction limits incense to its prescribed service. Neither altar supplies an alternative for the voluntary gift. -/
namespace Talmud.VoluntaryIncenseOnEitherAltar
open Catalog

def paragraph1 : List String := ["אבל", "צבור", "יהא", "מביא", "שמביא", "חובה", "כיוצא", "בה", "ת\"ל", "(שמות", "ל,", "ט)", "לא", "תעלו"]
def paragraph2 : List String := ["יכול", "לא", "יעלו", "על", "מזבח", "הפנימי", "אבל", "יעלו", "על", "מזבח", "החיצון", "ת\"ל", "(שמות", "לא,", "יא)", "את", "שמן", "המשחה", "ואת", "קטרת", "הסמים", "לקודש", "ככל", "אשר", "צויתיך", "יעשו", "אין", "לך", "אלא", "מה", "שאמור", "בענין"]

def words : List String := paragraph1 ++ paragraph2
abbrev excluded329 (plural prescribedOnly community outer : Bool) := if outer then prescribedOnly else plural || !community

theorem textualCase (c : Bool) :
    ((words.drop 0).take 8 = ["אבל", "צבור", "יהא", "מביא", "שמביא", "חובה", "כיוצא", "בה"] ∧
     (words.drop 12).take 2 = ["לא", "תעלו"]) ∧
    (excluded329 true false c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    ((words.drop 14).take 11 = ["יכול", "לא", "יעלו", "על", "מזבח", "הפנימי", "אבל", "יעלו", "על", "מזבח", "החיצון"] ∧
     (words.drop 40).take 6 = ["אין", "לך", "אלא", "מה", "שאמור", "בענין"]) ∧
    (excluded329 true true true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.VoluntaryIncenseOnEitherAltar
