import VerifiedTalmud.Catalog
/-! 48a:16. A verse and a baraita, one each, two in all. Reish Lakish is written ר״ל, here his name. Either the verse or the baraita supports Reish Lakish; Rava cites both. The first flag is the verse, the second the baraita. -/
namespace Talmud.VerseAndBaraitaForReishLakish
open Catalog

def words : List String := ["אמר", "רבא", "קרא", "ומתניתא", "מסייעי", "ליה", "לר\"ל", "קרא"]

abbrev supportCount (verse baraita : Nat) : Nat := verse + baraita
abbrev supported (verse baraita : Bool) : Bool := verse || baraita

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "קרא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["ליה", "לר\"ל"]) else
  false

theorem textualCase (v b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 4 = ["קרא", "ומתניתא", "מסייעי", "ליה"]) ∧
    (v = 1 → b = 1 → supportCount v b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold supportCount
  omega

theorem consequence (v b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 4 = ["מסייעי", "ליה", "לר\"ל", "קרא"]) ∧
    (supported true b = true ∧ supported v true = true ∧ supported false false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

end Talmud.VerseAndBaraitaForReishLakish
