import VerifiedTalmud.Catalog
/-! 82b:1–2. The number counts the trees bought. With three trees the buyer has no path, yet the ruling gives him room for a picker and his basket. Rabbi Elazar is taken as the Amora Rabbi Elazar ben Pedat. Only with three trees has he no path; with two he has one, since the trees stand on the seller’s land. -/
namespace Talmud.ThreeTreesWithoutAPath
open Catalog

def paragraph1 : List String := ["כמלוא", "אורה", "וסלו", "מתקיף", "לה", "ר'", "אלעזר", "השתא", "דרך", "אין", "לו", "אורה", "וסלו", "יש", "לו", "דרך", "אין", "לו", "דארעא", "אחריתי", "היא", "אורה", "וסלו", "יש", "לו"]
def paragraph2 : List String := ["א\"ר", "זירא", "מדברי", "רבינו", "נלמד", "שלשה", "הוא", "דאין", "לו", "דרך", "הא", "שנים", "יש", "לו", "דא\"ל", "בארעא", "דידך", "קיימי"]

def words : List String := paragraph1 ++ paragraph2
abbrev hasPath (trees : Nat) : Bool := decide (trees < 3)
abbrev pickerSpace (trees : Nat) : Bool := decide (trees ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 2 = ["ר'", "אלעזר"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["א\"ר", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 8).take 7 = ["דרך", "אין", "לו", "אורה", "וסלו", "יש", "לו"]) ∧
    (hasPath 3 = false ∧ pickerSpace 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 30).take 9 = ["שלשה", "הוא", "דאין", "לו", "דרך", "הא", "שנים", "יש", "לו"]) ∧
    (hasPath 2 = true ∧ pickerSpace 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeTreesWithoutAPath
