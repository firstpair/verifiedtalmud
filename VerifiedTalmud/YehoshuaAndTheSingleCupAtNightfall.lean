import VerifiedTalmud.Catalog
/-! 52a:1–2. Represent disregarding the voice by invariance under either announcement. Test the trigger for reserving the cup through the meal on Saturday night. -/
namespace Talmud.YehoshuaAndTheSingleCupAtNightfall
open Catalog

def paragraph1 : List String := ["ורבי", "יהושע", "היא", "דאמר", "אין", "משגיחין", "בבת", "קול"]
def paragraph2 : List String := ["וסברי", "בית", "שמאי", "דברכת", "היום", "עדיפא", "והתניא", "הנכנס", "לביתו", "במוצאי", "שבת", "מברך", "על", "היין", "ועל", "המאור", "ועל", "הבשמים", "ואחר", "כך", "אומר", "הבדלה", "ואם", "אין", "לו", "אלא", "כוס", "אחד", "מניחו", "לאחר", "המזון", "ומשלשלן", "כולן", "לאחריו"]

def words : List String := paragraph1 ++ paragraph2
abbrev judgment (prior _voice : Bool) := prior
abbrev afterMeal (cups : Nat) := cups = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 8 = ["ורבי", "יהושע", "היא", "דאמר", "אין", "משגיחין", "בבת", "קול"]) ∧
    (judgment p true = p ∧ judgment p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 30).take 12 = ["ואם", "אין", "לו", "אלא", "כוס", "אחד", "מניחו", "לאחר", "המזון", "ומשלשלן", "כולן", "לאחריו"]) ∧
    (afterMeal 1 ∧ ¬ afterMeal 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehoshuaAndTheSingleCupAtNightfall
