import VerifiedTalmud.Catalog
/-! 52b:17–18. The first flag selects the first baraita, the second says the side meant is the one toward the Ark. The first baraita begins at the side toward the Ark, far from the priest; the second at the side near him. The first flag says the priest starts at the far side, the second that he was warned against burning himself, as the mishna he cites instructs. Once he is warned, only starting at the far side is safe. -/
namespace Talmud.PilingTheIncenseFromTheFarSide
open Catalog

def paragraph17 : List String := ["צבר", "את", "הקטרת", "על", "גבי", "גחלים", "תנן", "כמאן", "דאמר", "צוברה", "תני", "חדא", "צוברה", "פנימה", "שהיא", "חוצה", "לו", "ותניא", "אידך", "צוברה", "חוצה", "שהיא", "פנימה", "לו"]
def paragraph18 : List String := ["אמר", "אביי", "תנאי", "היא", "ואמר", "אביי", "מסתברא", "כמאן", "דאמר", "פנימה", "שהיא", "חוצה", "לו", "דתנן", "מלמדין", "אותו", "הזהר"]

def words : List String := paragraph17 ++ paragraph18
abbrev startsAtArkSide (firstBaraita towardArk : Bool) := firstBaraita == towardArk
abbrev safeStart (farSide warned : Bool) := farSide || !warned

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 24).take 4 = ["אמר", "אביי", "תנאי", "היא"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 5 = ["צוברה", "פנימה", "שהיא", "חוצה", "לו"]) ∧
    (startsAtArkSide f a = true ↔ (f = true ∧ a = true) ∨ (f = false ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 28).take 6 = ["ואמר", "אביי", "מסתברא", "כמאן", "דאמר", "פנימה"]) ∧
    (safeStart s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PilingTheIncenseFromTheFarSide
