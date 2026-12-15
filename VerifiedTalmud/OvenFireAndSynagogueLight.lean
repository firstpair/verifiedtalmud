import VerifiedTalmud.Catalog
/-! 53a:17–20. The flags mark that it is the end, when the fire is no longer needed for heating, and that its light is used. At the beginning the fire serves only for heating, and no blessing is said. The flags mark that an important person is present (the light is lit in his honor) and that the light is kindled for illumination. A blessing is said only without an important person. -/
namespace Talmud.OvenFireAndSynagogueLight
open Catalog

def paragraph17 : List String := ["תני", "חדא", "אור", "של", "תנור", "ושל", "כירים", "מברכין", "עליו", "ותניא", "אידך", "אין", "מברכין", "עליו"]
def paragraph18 : List String := ["לא", "קשיא", "הא", "בתחלה", "הא", "לבסוף"]
def paragraph19 : List String := ["תני", "חדא", "אור", "של", "בית", "הכנסת", "ושל", "בית", "המדרש", "מברכין", "עליו", "ותניא", "אידך", "אין", "מברכין", "עליו"]
def paragraph20 : List String := ["ל\"ק", "הא", "דאיכא", "אדם", "חשוב", "הא", "דליכא", "אדם", "חשוב"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev blessOven (atEnd : Bool) (usedForLight : Bool) : Bool := atEnd && usedForLight
abbrev blessSynagogueLight (importantPerson : Bool) (forLight : Bool) : Bool := !importantPerson && forLight

theorem textualCase (e l : Bool) :
    ((words.drop 16).take 4 = ["הא", "בתחלה", "הא", "לבסוף"]) ∧
    (blessOven e l = true ↔ e = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem consequence (i f : Bool) :
    ((words.drop 37).take 8 = ["הא", "דאיכא", "אדם", "חשוב", "הא", "דליכא", "אדם", "חשוב"]) ∧
    (blessSynagogueLight i f = true ↔ i = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

end Talmud.OvenFireAndSynagogueLight
