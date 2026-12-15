import VerifiedTalmud.Catalog
/-! 36a:18–21. Record the three successive derivations using the phrase directly. Transfer the stated restriction by juxtaposition to burning, distinguishing the source service from the derived service. -/
namespace Talmud.ExplicitAndAnalogicalServiceRestrictions
open Catalog

def paragraph18 : List String := ["הגשות", "דכתיב", "(ויקרא", "ו,", "ז)", "וזאת", "תורת", "המנחה", "הקרב", "אותה", "בני", "אהרן", "בני", "אהרן", "ולא", "בנות", "אהרן"]
def paragraph19 : List String := ["קמיצות", "דכתיב", "(ויקרא", "ב,", "ב)", "והביאה", "אל", "בני", "אהרן", "וקמץ", "בני", "אהרן", "ולא", "בנות", "אהרן"]
def paragraph20 : List String := ["הקטרות", "דכתיב", "(ויקרא", "ג,", "ה)", "והקטירו", "אותו", "בני", "אהרן", "בני", "אהרן", "ולא", "בנות", "אהרן"]
def paragraph21 : List String := ["המליקות", "דכתיב", "(ויקרא", "א,", "טו)", "ומלק", "והקטיר", "איתקש", "מליקה", "להקטרה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev explicitServices := ["bringing near", "handful", "burning"]
abbrev sourceService (s : String) := if s = "pinching" then "burning" else s

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 11).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 0).take 1 = ["הגשות"] ∧
     (words.drop 8).take 4 = ["הקרב", "אותה", "בני", "אהרן"] ∧
     (words.drop 17).take 1 = ["קמיצות"] ∧
     (words.drop 22).take 5 = ["והביאה", "אל", "בני", "אהרן", "וקמץ"] ∧
     (words.drop 32).take 1 = ["הקטרות"] ∧
     (words.drop 37).take 4 = ["והקטירו", "אותו", "בני", "אהרן"]) ∧
    (explicitServices.length = 3 ∧ "pinching" ∉ explicitServices) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     (words.drop 46).take 1 = ["המליקות"] ∧
     (words.drop 53).take 3 = ["איתקש", "מליקה", "להקטרה"]) ∧
    (sourceService "pinching" = "burning" ∧ sourceService "pinching" ∈ explicitServices) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExplicitAndAnalogicalServiceRestrictions
