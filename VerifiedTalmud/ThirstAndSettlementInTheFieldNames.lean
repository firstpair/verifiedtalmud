import VerifiedTalmud.Catalog
/-! 2a:7–8. The Aramaic rendering of faintness supplies the comparison for a field requiring supplementary water. The language of settlement is applied to the field sustained by rainfall in this two-field comparison. -/
namespace Talmud.ThirstAndSettlementInTheFieldNames
open Catalog

def paragraph7 : List String := ["ומאי", "משמע", "דהאי", "בית", "השלחין", "לישנא", "דצחותא", "היא", "דכתיב", "(דברים", "כה,", "יח)", "ואתה", "עיף", "ויגע", "ומתרגמינן", "ואת", "משלהי", "ולאי"]
def paragraph8 : List String := ["ומאי", "משמע", "דהאי", "בית", "הבעל", "לישנא", "דמייתבותא", "היא", "דכתיב", "(ישעיהו", "סב,", "ה)", "כי", "יבעל", "בחור", "בתולה", "ומתרגמינן", "ארי", "כמה", "דמיתותב", "עולם", "עם", "בתולתא", "יתייתבון", "בגויך", "בנייך"]

def words : List String := paragraph7 ++ paragraph8
inductive Field where | irrigated | rainFed deriving DecidableEq
open Field
inductive Gloss where | thirsty | settled deriving DecidableEq
open Gloss
abbrev gloss : Field → Gloss | irrigated => thirsty | rainFed => settled
abbrev needsWater (f : Field) := f = irrigated

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 28).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (f : Field) :
    (inPassage «isaiah» = true ∧
     (words.drop 3).take 5 = ["בית", "השלחין", "לישנא", "דצחותא", "היא"] ∧
     (words.drop 16).take 3 = ["ואת", "משלהי", "ולאי"]) ∧
    (gloss f = thirsty ↔ needsWater f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Field) :
    (inPassage «isaiah» = true ∧
     (words.drop 22).take 5 = ["בית", "הבעל", "לישנא", "דמייתבותא", "היא"] ∧
     (words.drop 28).take 3 = ["(ישעיהו", "סב,", "ה)"] ∧
     (words.drop 42).take 3 = ["יתייתבון", "בגויך", "בנייך"]) ∧
    (gloss f = settled ↔ ¬ needsWater f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThirstAndSettlementInTheFieldNames
