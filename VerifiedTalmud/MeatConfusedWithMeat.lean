import VerifiedTalmud.Catalog
/-! 34a:2–3. The flags say whether each of two foods is meat. Meat is mistaken for meat, but meat is not mistaken for produce; so a purity rule for sacrificial meat reaches other meat and not fruit. Purity levels are numbered: 1 the purity of teruma, 2 the purity of sacrificial food. The flag says the mishna follows Rabbi Yehoshua (ben Ḥananya). Ulla reports that his colleagues set the mishna at the level of sacrificial purity and not according to Rabbi Yehoshua. -/
namespace Talmud.MeatConfusedWithMeat
open Catalog

def paragraph2 : List String := ["אלא", "מאי", "בקדשים", "חיה", "בקדשים", "מי", "איכא", "בשר", "בבשר", "מיחלף", "בשר", "בפירי", "לא", "מיחלף"]
def paragraph3 : List String := ["אמר", "עולא", "חבריא", "אמרין", "בחולין", "שנעשו", "על", "טהרת", "הקדש", "ודלא", "כרבי", "יהושע"]

def words : List String := paragraph2 ++ paragraph3
abbrev confused (firstIsMeat secondIsMeat : Bool) : Bool := firstIsMeat && secondIsMeat
abbrev matchesMishna (purityLevel : Nat) (followsYehoshua : Bool) : Bool := purityLevel == 2 && !followsYehoshua

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 14).take 3 = ["אמר", "עולא", "חבריא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 3 = ["ודלא", "כרבי", "יהושע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 7).take 7 = ["בשר", "בבשר", "מיחלף", "בשר", "בפירי", "לא", "מיחלף"]) ∧
    (confused true m = m ∧ confused false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (y : Bool) (l : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 18).take 8 = ["בחולין", "שנעשו", "על", "טהרת", "הקדש", "ודלא", "כרבי", "יהושע"]) ∧
    (matchesMishna 2 false = true ∧ matchesMishna 1 y = false ∧ matchesMishna l true = false) := by
  refine ⟨by decide, ?_⟩
  simp [matchesMishna]

end Talmud.MeatConfusedWithMeat
