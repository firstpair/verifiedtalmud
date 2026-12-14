import VerifiedTalmud.Catalog
/-! 88a:10–11. The flags mark selecting the vegetables and deciding in his heart to buy them. With both he acquires them and owes tithes; then he tithes and pays the seller for the tithe. The flags mark the decision and a God-fearing buyer like Rav Safra, who “speaks truth in his heart”. Only such a buyer is bound by his decision. -/
namespace Talmud.VegetablesBoughtByDecisionInTheHeart
open Catalog

def paragraph10 : List String := ["גמר", "בלבו", "לקנותו", "קנה", "ונתחייב", "במעשר", "להחזירו", "אי", "אפשר", "שכבר", "נתחייב", "במעשר", "ולעשרו", "א\"א", "שכבר", "מפחיתן", "בדמים", "הא", "כיצד", "מעשרו", "ונותן", "לו", "דמי", "מעשר"]
def paragraph11 : List String := ["אטו", "משום", "דגמר", "בלבו", "לקנות", "קנה", "ונתחייב", "במעשר", "אמר", "רב", "הושעיא", "הכא", "בירא", "שמים", "עסקינן", "כגון", "רב", "ספרא", "דקיים", "בנפשיה", "(תהלים", "טו,", "ב)", "ודובר", "אמת", "בלבבו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev acquired (selected decided : Bool) : Bool := selected && decided
abbrev bindsByThought (decided godFearing : Bool) : Bool := decided && godFearing

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 33).take 2 = ["רב", "הושעיא"]) else
  if p = «rav-safra» then decide ((words.drop 39).take 3 = ["כגון", "רב", "ספרא"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 0).take 6 = ["גמר", "בלבו", "לקנותו", "קנה", "ונתחייב", "במעשר"]) ∧
    (acquired s d = true ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (d g : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 35).take 4 = ["הכא", "בירא", "שמים", "עסקינן"]) ∧
    (bindsByThought d g = true ↔ d = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

end Talmud.VegetablesBoughtByDecisionInTheHeart
