import VerifiedTalmud.Catalog
/-! 38a:13–14. The first flag says the ruling follows Rabbi Meir, the second that he sells to himself. Rabbi Meir says he does not touch it. The Sages let him sell in court, to others and not to himself, like charity collectors who exchange coins for others but not for themselves. -/
namespace Talmud.RottingDepositSoldToOthers
open Catalog

def paragraph13 : List String := ["מיתיבי", "המפקיד", "פירות", "אצל", "חבירו", "והרקיבו", "יין", "והחמיץ", "שמן", "והבאיש", "דבש", "והדביש", "הרי", "זה", "לא", "יגע", "בהן", "דברי", "ר\"מ", "וחכמים", "אומרים", "עושה", "להם", "תקנה", "ומוכרן", "בבית", "דין", "וכשהוא", "מוכרן", "מוכרן", "לאחרים", "ואינו", "מוכרן", "לעצמו"]
def paragraph14 : List String := ["כיוצא", "בו", "גבאי", "צדקה", "בזמן", "שאין", "להם", "עניים", "לחלק", "פורטין", "לאחרים", "ואין", "פורטין", "לעצמן", "גבאי", "תמחוי", "בזמן", "שאין", "להם", "עניים", "לחלק", "מוכרין", "לאחרים", "ואין", "מוכרין", "לעצמן"]

def words : List String := paragraph13 ++ paragraph14
abbrev maySell (meirView toSelf : Bool) : Bool := !meirView && !toSelf

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["הרי", "זה", "לא", "יגע", "בהן"]) ∧
    (maySell true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 43).take 5 = ["פורטין", "לאחרים", "ואין", "פורטין", "לעצמן"]) ∧
    (maySell a b = true ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RottingDepositSoldToOthers
