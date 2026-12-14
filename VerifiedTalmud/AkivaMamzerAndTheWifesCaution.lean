import VerifiedTalmud.Catalog
/-! 94a:7. On his view the offspring of such a union is a mamzer; the second flag marks his view. One might think the woman checks carefully for fear of harming her offspring; the conclusion is that she is concerned only for her own ruin, so the second flag is false. -/
namespace Talmud.AkivaMamzerAndTheWifesCaution
open Catalog

def words : List String := ["אלא", "כי", "איצטריך", "לר\"ע", "איצטריך", "סד\"א", "הואיל", "וא\"ר", "עקיבא", "יש", "ממזר", "מחייבי", "לאוין", "אימא", "חיישא", "אקלקולא", "דזרעא", "ודייקא", "קמ\"ל", "(דאקלקולא", "דידה", "חיישא", "אקלקולא", "דזרעא", "לא", "חיישא)"]

abbrev mamzer (forbiddenUnion akivaView : Bool) := forbiddenUnion && akivaView
abbrev investigates (ownHarm offspringHarmMatters : Bool) := ownHarm || offspringHarmMatters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 4 = ["יש", "ממזר", "מחייבי", "לאוין"]) ∧
    (mamzer true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 5 = ["אימא", "חיישא", "אקלקולא", "דזרעא", "ודייקא"]) ∧
    (investigates o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AkivaMamzerAndTheWifesCaution
