import VerifiedTalmud.Catalog
/-! 43a:8. Ḥananya reports the decision of his father’s brother. The decision divides the cases between the two authorities. -/
namespace Talmud.ShipAndPenRulings
open Catalog

def words : List String := ["אין", "והתניא", "חנניא", "(בן", "אחי", "רבי", "יהושע)", "אומר", "כל", "אותו", "היום", "ישבו", "ודנו", "בדבר", "הלכה", "אמש", "הכריע", "אחי", "אבא", "הלכה", "כרבן", "גמליאל", "בספינה", "והלכה", "כרבי", "עקיבא", "בדיר", "וסהר:"]

abbrev ruledLike (ship : Bool) : Person := if ship then «rabban-gamliel» else «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» then decide ((words.drop 2).take 1 = ["חנניא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 21).take 1 = ["גמליאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 4 = ["הלכה", "כרבן", "גמליאל", "בספינה"]) ∧
    (ruledLike true = «rabban-gamliel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 23).take 5 = ["והלכה", "כרבי", "עקיבא", "בדיר", "וסהר:"]) ∧
    (ruledLike false = «rabbi-akiva» ∧ ruledLike true ≠ ruledLike false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShipAndPenRulings
