import VerifiedTalmud.Catalog
/-! 9b:12–13. The flag marks the first tanna; the number counts the men. The first tanna stones all of them, Rabbi only the first, the rest being strangled. The flags mark betrothal by a document and her still being a virgin. When she was betrothed by a document, intercourse with her as a betrothed virgin is punished by stoning. -/
namespace Talmud.TenMenAndTheBetrothedVirgin
open Catalog

def paragraph12 : List String := ["מאי", "היא", "דתניא", "באו", "עליה", "י'", "אנשים", "ועדיין", "היא", "בתולה", "כולן", "בסקילה", "רבי", "אומר", "אומר", "אני", "הראשון", "בסקילה", "וכולן", "בחנק"]
def paragraph13 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "משכחת", "לה", "כגון", "שקדשה", "בשטר", "הואיל", "וגומר", "ומוציא", "גומר", "ומכניס"]

def words : List String := paragraph12 ++ paragraph13
abbrev stoned (rabbisView : Bool) (men : Nat) : Nat := if rabbisView then men else 1
abbrev stoningCase (byDocument stillVirgin : Bool) : Bool := byDocument && stillVirgin

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 12).take 2 = ["רבי", "אומר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 21).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 2 = ["כולן", "בסקילה"]) ∧
    (stoned true n = n ∧ stoned false n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [stoned]

theorem consequence (v : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 28).take 2 = ["שקדשה", "בשטר"]) ∧
    (stoningCase true v = v ∧ stoningCase false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TenMenAndTheBetrothedVirgin
