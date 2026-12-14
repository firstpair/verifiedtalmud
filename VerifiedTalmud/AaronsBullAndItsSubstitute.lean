import VerifiedTalmud.Catalog
/-! 50b:10–12. The first flag marks an offering with a fixed time, the second one brought by an individual. The bull of Yom Kippur has a fixed time and is an individual offering, so it does both. The first flag marks a substitute for a sin offering, the second a weekday. The bull is a sin offering, so its substitute is left to die and is never offered even on a weekday. -/
namespace Talmud.AaronsBullAndItsSubstitute
open Catalog

def paragraph10 : List String := ["האי", "זבח", "היכי", "דמי", "אילימא", "דיחיד", "מי", "דחי", "שבת", "וטומאה", "אלא", "דצבור", "מי", "עושה", "תמורה", "אלא", "לאו", "דפר", "ודוחה", "את", "השבת", "ואת", "הטומאה", "דקביע", "ליה", "זמן", "ועושה", "תמורה", "דקרבן", "יחיד", "הוא"]
def paragraph11 : List String := ["אמר", "רב", "ששת", "לא", "באילו", "של", "אהרן"]
def paragraph12 : List String := ["הכי", "נמי", "מסתברא", "דאי", "סלקא", "דעתך", "דפרו", "תמורה", "דפר", "שבת", "וטומאה", "הוא", "דלא", "דחיא", "הא", "בחול", "מקריב", "קרבה", "הא", "תמורת", "חטאת", "היא", "ותמורת", "חטאת", "למיתה", "אזלא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev overridesAndSubstitutes (fixedTime individual : Bool) := fixedTime && individual
abbrev offeredOnWeekday (substituteForSinOffering weekday : Bool) := weekday && !substituteForSinOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 31).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 23).take 5 = ["דקביע", "ליה", "זמן", "ועושה", "תמורה"]) ∧
    (overridesAndSubstitutes true true = true ∧ overridesAndSubstitutes false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 60).take 4 = ["ותמורת", "חטאת", "למיתה", "אזלא"]) ∧
    (offeredOnWeekday true w = false ∧ offeredOnWeekday false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AaronsBullAndItsSubstitute
