import VerifiedTalmud.Catalog
/-! 17a:2–3. The flags mark that the priest immersed that day and that he performed the service. Rabbi Simai finds a hint that such a priest who served desecrated the service. The flags mark that the impure priest is already covered by another verse (Leviticus 22:2) and that this verse is otherwise free. Only when both hold is the verse assigned to one who immersed that day. -/
namespace Talmud.SimaiOnTheTevulYomWhoServed
open Catalog

def paragraph2 : List String := ["טבול", "יום:", "מנלן", "דתניא", "רבי", "סימאי", "אומר", "רמז", "לטבול", "יום", "שאם", "עבד", "חילל", "מנין", "ת\"ל", "(ויקרא", "כא,", "ו)", "קדושים", "יהיו", "ולא", "יחללו"]
def paragraph3 : List String := ["אם", "אינו", "ענין", "לטמא", "דנפיק", "(ויקרא", "כב,", "ב)", "מוינזרו", "תנהו", "ענין", "לטבול", "יום"]

def words : List String := paragraph2 ++ paragraph3
abbrev desecrates (tevulYom served : Bool) : Bool := tevulYom && served
abbrev verseForTevulYom (impureCoveredElsewhere verseFree : Bool) : Bool := impureCoveredElsewhere && verseFree

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((words.drop 4).take 2 = ["רבי", "סימאי"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 7).take 6 = ["רמז", "לטבול", "יום", "שאם", "עבד", "חילל"]) ∧
    (desecrates t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (c f : Bool) :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 31).take 4 = ["תנהו", "ענין", "לטבול", "יום"]) ∧
    (verseForTevulYom c f = true → c = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.SimaiOnTheTevulYomWhoServed
