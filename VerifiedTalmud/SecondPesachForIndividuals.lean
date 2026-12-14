import VerifiedTalmud.Catalog
/-! 69b:3–4. The flags mark a duty that applies to the community and a community that already offered the first Pesaḥ. Impurity does not stop the community, so the individual is exempt too. The second Pesaḥ does not apply to the community, yet it binds an individual, because the community already offered the first. -/
namespace Talmud.SecondPesachForIndividuals
open Catalog

def paragraph3 : List String := ["טומאה", "דאי", "כוליה", "ציבורא", "טמאין", "נינהו", "לא", "מדינן", "עלייהו", "אלא", "עבדי", "בטומאה", "יחיד", "נמי", "פטור"]
def paragraph4 : List String := ["א\"ל", "רב", "הונא", "בריה", "דרב", "יהושע", "לרבא", "והרי", "פסח", "שני", "דליתיה", "בציבור", "ואיתיה", "ביחיד", "א\"ל", "שאני", "התם", "דהא", "עבד", "ליה", "ציבורא", "בראשון"]

def words : List String := paragraph3 ++ paragraph4
abbrev individualBound (appliesToPublic publicDidFirst : Bool) := appliesToPublic || publicDidFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 16).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rava» then decide ((words.drop 21).take 1 = ["לרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["טומאה", "דאי", "כוליה", "ציבורא", "טמאין", "נינהו", "לא", "מדינן", "עלייהו"] ∧
     (words.drop 12).take 3 = ["יחיד", "נמי", "פטור"]) ∧
    (individualBound false false = false ∧ (individualBound a false = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 7 = ["והרי", "פסח", "שני", "דליתיה", "בציבור", "ואיתיה", "ביחיד"]) ∧
    (individualBound a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SecondPesachForIndividuals
