import VerifiedTalmud.Catalog
/-! 29a:19. Rav Bivi bar Abaye excludes the rainy season because the petition is required. Mar Zutra’s proposed addition would remove that omission exactly then. This does not imply that the proposed wording is accepted. For a policy that inserts the petition only when needed, avoiding an omission in every case forces the choice of insertion to coincide with the season. -/
namespace Talmud.BiviAndTheRequestForRain
open Catalog

def words : List String := ["אמר", "רב", "ביבי", "בר", "אביי", "כל", "השנה", "כולה", "מתפלל", "אדם", "הביננו", "חוץ", "מימות", "הגשמים", "מפני", "שצריך", "לומר", "שאלה", "בברכת", "השנים", "מתקיף", "לה", "מר", "זוטרא", "ונכללה", "מכלל", "ודשננו", "בנאות", "ארצך", "ותן", "טל", "ומטר"]

def lacksRequest (season inserted : Bool) := season && !inserted

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 1).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «mar-zutra» then decide ((words.drop 22).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 11).take 9 = ["חוץ", "מימות", "הגשמים", "מפני", "שצריך", "לומר", "שאלה", "בברכת", "השנים"] ∧
     (words.drop 24).take 2 = ["ונכללה", "מכלל"]) ∧
    (lacksRequest s false ≠ lacksRequest s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 26).take 6 = ["ודשננו", "בנאות", "ארצך", "ותן", "טל", "ומטר"]) ∧
    (((lacksRequest s i = false) ∧ (i = true → s = true)) ↔ i = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.BiviAndTheRequestForRain
