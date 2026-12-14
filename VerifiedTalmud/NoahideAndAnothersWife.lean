import VerifiedTalmud.Catalog
/-! 58b:15–16. The flags give the liability of each. The second flag marks relations in an unnatural manner, excluded by “and shall cleave”. -/
namespace Talmud.NoahideAndAnothersWife
open Catalog

def paragraph15 : List String := ["אמר", "רבא", "מי", "איכא", "מידי", "דישראל", "לא", "מיחייב", "וכותי", "מיחייב"]
def paragraph16 : List String := ["אלא", "אמר", "רבא", "בן", "נח", "שבא", "על", "אשת", "חבירו", "שלא", "כדרכה", "פטור", "מאי", "טעמא", "באשתו", "ולא", "באשת", "חבירו", "ודבק", "ולא", "שלא", "כדרכה"]

def words : List String := paragraph15 ++ paragraph16
abbrev possible (israelLiable noahideLiable : Bool) := israelLiable || !noahideLiable
abbrev exempt (anothersWife unnatural : Bool) := anothersWife && unnatural

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["מי", "איכא", "מידי", "דישראל", "לא", "מיחייב"]) ∧
    (possible false n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 4 = ["ודבק", "ולא", "שלא", "כדרכה"]) ∧
    (exempt true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.NoahideAndAnothersWife
