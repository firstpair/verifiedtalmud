import VerifiedTalmud.Catalog
/-! 123a:16–17. Once most of it is torn it is no longer joined and is pure. The first flag is that most is torn; the second that the cloak was immersed that day. It was taught only of a cloak immersed that day; any other cloak is not made pure this way. -/
namespace Talmud.TornCloakOfATevulYom
open Catalog

def paragraph16 : List String := ["תנן", "התם", "טלית", "שהתחיל", "בה", "לקורעה", "כיון", "שנקרע", "רובה", "שוב", "אינו", "חבור", "וטהורה"]
def paragraph17 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "בטלית", "טבולת", "יום"]

def words : List String := paragraph16 ++ paragraph17
abbrev pureByTearing (mostTorn tevulYomCloak : Bool) := mostTorn && tevulYomCloak

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 17).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 6).take 7 = ["כיון", "שנקרע", "רובה", "שוב", "אינו", "חבור", "וטהורה"]) ∧
    (pureByTearing m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 20).take 6 = ["לא", "שנו", "אלא", "בטלית", "טבולת", "יום"]) ∧
    (pureByTearing m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TornCloakOfATevulYom
