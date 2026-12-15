import VerifiedTalmud.Catalog
/-! 5a:8–9. The reply treats idolatry as general rejection. Assume that status prevents reliance in the two cases compared. The aligned explanation identifies Rava’s case as eating unslaughtered meat out of appetite. Assume other requirements are met. -/
namespace Talmud.RavasNarrowerReadingOfTheTransgressor
open Catalog

def paragraph8 : List String := ["לא", "לעולם", "אימא", "לך", "מומר", "לעבודת", "כוכבים", "לא", "דאמר", "מר", "חמורה", "עבודת", "כוכבים", "שכל", "הכופר", "בה", "כמודה", "בכל", "התורה", "כולה"]
def paragraph9 : List String := ["אלא", "מומר", "לאותו", "דבר", "וכדרבא"]

def words : List String := paragraph8 ++ paragraph9
inductive Case where | idolatry | appetite deriving DecidableEq
abbrev treatedAsGeneral (c : Case) := c = .idolatry
abbrev rely (c : Case) := ¬ treatedAsGeneral c

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 1 = ["וכדרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["מומר", "לעבודת", "כוכבים", "לא"]) ∧
    (treatedAsGeneral .idolatry ∧ ¬ rely .idolatry) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Case) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["אלא", "מומר", "לאותו", "דבר", "וכדרבא"]) ∧
    (rely c ↔ c = .appetite) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RavasNarrowerReadingOfTheTransgressor
