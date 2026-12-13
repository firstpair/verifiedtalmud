import VerifiedTalmud.Catalog
/-! 10a:6. Model Rabbi Yehuda’s teaching as a fixed loss divided between voluntary giving and a residual charge. Divisibility into parts is a modelling assumption. -/
namespace Talmud.PredeterminedLoss
open Catalog

def words : List String := ["דרש", "רבי", "יהודה", "ברבי", "שלום", "כשם", "שמזונותיו", "של", "אדם", "קצובין", "לו", "מראש", "השנה", "כך", "חסרונותיו", "של", "אדם", "קצובין", "לו", "מראש", "השנה", "זכה", "הלא", "פרוס", "לרעב", "לחמך", "לא", "זכה", "ועניים", "מרודים", "תביא", "בית"]

def remaining (loss donated : Nat) := loss - donated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-b-rabbi-shalom» then decide ((words.drop 1).take 4 = ["רבי", "יהודה", "ברבי", "שלום"]) else
  false

theorem conservation (loss donated : Nat) (h : donated ≤ loss) :
    (inPassage «rabbi-yehuda-b-rabbi-shalom» = true ∧
     (words.drop 13).take 8 = ["כך", "חסרונותיו", "של", "אדם", "קצובין", "לו", "מראש", "השנה"] ∧
     (words.drop 21).take 5 = ["זכה", "הלא", "פרוס", "לרעב", "לחמך"]) ∧
    (donated + remaining loss donated = loss) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

theorem strict (loss a b : Nat) (h : a < b) (k : b ≤ loss) :
    (inPassage «rabbi-yehuda-b-rabbi-shalom» = true ∧
     (words.drop 26).take 6 = ["לא", "זכה", "ועניים", "מרודים", "תביא", "בית"]) ∧
    (remaining loss b < remaining loss a) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

end Talmud.PredeterminedLoss
