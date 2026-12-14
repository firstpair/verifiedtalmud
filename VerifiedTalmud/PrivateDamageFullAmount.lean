import VerifiedTalmud.Catalog
/-! 14a:16–18. The two flags indicate rights of entry for the injured party and the party responsible for damage. Compare Rabbi Tarfon’s full amount here with a hypothetical half payment for a loss of twice n. -/
namespace Talmud.PrivateDamageFullAmount
open Catalog

def paragraph16 : List String := ["גופא", "ארבעה", "כללות", "היה", "רבי", "שמעון", "בן", "אלעזר", "אומר", "בנזקין", "כל", "שהוא", "רשות", "לניזק", "ולא", "למזיק", "חייב", "בכל"]
def paragraph17 : List String := ["על", "הכל", "לא", "קתני", "אלא", "חייב", "בכל", "בכולי", "נזק"]
def paragraph18 : List String := ["מני", "רבי", "טרפון", "היא", "דאמר", "משונה", "קרן", "בחצר", "הניזק", "נזק", "שלם", "משלם"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev privateCase (victim liableParty : Bool) := victim && !liableParty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 7).take 1 = ["אלעזר"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 29).take 1 = ["טרפון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 10).take 8 = ["כל", "שהוא", "רשות", "לניזק", "ולא", "למזיק", "חייב", "בכל"]) ∧
    (privateCase a b ≠ privateCase b a ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 25).take 2 = ["בכולי", "נזק"] ∧
     (words.drop 36).take 3 = ["נזק", "שלם", "משלם"]) ∧
    (2*n - (2*n)/2 = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PrivateDamageFullAmount
