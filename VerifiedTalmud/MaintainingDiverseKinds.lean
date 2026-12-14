import VerifiedTalmud.Catalog
/-! 2b:12–13. The whole baraita follows Rabbi Akiva, who flogs even one who maintains diverse kinds. The first flag is sowing; the second maintaining; the third Rabbi Akiva’s view. The verse teaches sowing; Rabbi Akiva derives maintaining from the inverted wording, “diverse kinds, your field you shall not”. One who sows is liable in any case. -/
namespace Talmud.MaintainingDiverseKinds
open Catalog

def paragraph12 : List String := ["כולה", "ר'", "עקיבא", "היא", "ומאי", "טעם", "קאמר", "מאי", "טעם", "המנכש", "והמחפה", "בכלאים", "לוקה", "משום", "מקיים", "שר\"ע", "אומר", "אף", "המקיים"]
def paragraph13 : List String := ["מאי", "טעמא", "דר'", "עקיבא", "דתניא", "(ויקרא", "יט,", "יט)", "שדך", "לא", "תזרע", "כלאים", "אין", "לי", "אלא", "זורע", "מקיים", "מניין"]

def words : List String := paragraph12 ++ paragraph13
abbrev flogged (sows maintains akivaView : Bool) := sows || (maintains && akivaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 4 = ["כולה", "ר'", "עקיבא", "היא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 6 = ["המנכש", "והמחפה", "בכלאים", "לוקה", "משום", "מקיים"]) ∧
    (flogged false true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 6 = ["אין", "לי", "אלא", "זורע", "מקיים", "מניין"]) ∧
    (flogged true m a = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.MaintainingDiverseKinds
