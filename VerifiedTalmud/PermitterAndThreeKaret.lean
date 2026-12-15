import VerifiedTalmud.Catalog
/-! 46a:15–16. Piggul applies to anything that has a permitting agent, and blood is itself the permitting agent. The flags mark having a permitter and being the permitter. Rabbi Yoḥanan asks why karet is written three times; one states the penalty, leaving two to be expounded. The numbers are the mentions and the one needed for the penalty. -/
namespace Talmud.PermitterAndThreeKaret
open Catalog

def paragraph15 : List String := ["אבל", "פיגול", "לא", "צריך", "קרא", "דתנן", "כל", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח", "חייבין", "עליו", "משום", "פיגול", "ודם", "גופיה", "מתיר", "הוא"]
def paragraph16 : List String := ["אמר", "רבי", "יוחנן", "שלשה", "כריתות", "בשלמים", "למה"]

def words : List String := paragraph15 ++ paragraph16
abbrev piggulApplies (hasPermitter isPermitter : Bool) : Bool := hasPermitter && !isPermitter
abbrev extraMentions (mentions needed : Nat) : Nat := mentions - needed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 4 = ["ודם", "גופיה", "מתיר", "הוא"]) ∧
    (piggulApplies true true = false ∧ piggulApplies true false = true ∧ piggulApplies false x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["שלשה", "כריתות", "בשלמים", "למה"]) ∧
    (extraMentions 3 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermitterAndThreeKaret
