import VerifiedTalmud.Catalog
/-! 80a:18–19. Renting from his wife. A man’s wife may join the eruv without his knowledge. The rule is cited from Rabbi Ḥanina through a sage given by an abbreviation; neither is named here. -/
namespace Talmud.RentingFromTheWife
open Catalog

def paragraph18 : List String := ["ההוא", "טורזינא", "דהוה", "בשיבבותיה", "דרבי", "זירא", "א\"ל", "אוגיר", "לן", "רשותך", "לא", "אוגיר", "להו", "אתו", "לקמיה", "דר'", "זירא", "אמרו", "ליה", "מהו", "למיגר", "מדביתהו"]
def paragraph19 : List String := ["אמר", "להו", "הכי", "אמר", "ר\"ל", "משמיה", "דגברא", "רבה", "ומנו", "רבי", "חנינא", "אשתו", "של", "אדם", "מערבת", "שלא", "מדעתו"]

def words : List String := paragraph18 ++ paragraph19
abbrev mayCarry (ownerRented wifeRented : Bool) := ownerRented || wifeRented
abbrev eruvStands (wifeJoined husbandKnew : Bool) := wifeJoined

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["דרבי", "זירא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 19).take 3 = ["מהו", "למיגר", "מדביתהו"]) ∧
    (mayCarry false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w k : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 33).take 6 = ["אשתו", "של", "אדם", "מערבת", "שלא", "מדעתו"]) ∧
    (eruvStands w k = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases k <;> decide

end Talmud.RentingFromTheWife
