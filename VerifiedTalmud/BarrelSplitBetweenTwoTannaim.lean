import VerifiedTalmud.Catalog
/-! 41a:6–7. The first flag marks Rabbi Akiva’s requirement that the owner know of the return; the second marks that he knew. Rabbi Akiva, cited only by abbreviation, is not linked. The flags mark whether each clause follows Rabbi Akiva. The first clause follows Rabbi Yishmael and the latter Rabbi Akiva, so two tannaim are needed; Rabbi Yoḥanan offers a reward to whoever explains it by one. -/
namespace Talmud.BarrelSplitBetweenTwoTannaim
open Catalog

def paragraph6 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "לא", "יחדו", "דלאו", "מקומה", "הוא", "אלא", "אפילו", "יחדו", "נמי", "דמקומה", "הוא", "בעינן", "דעת", "בעלים"]
def paragraph7 : List String := ["רישא", "רבי", "ישמעאל", "וסיפא", "ר\"ע", "אין", "דא\"ר", "יוחנן", "מאן", "דמתרגם", "לי", "חבית", "אליבא", "דחד", "תנא", "מובלנא", "מאניה", "בתריה", "לבי", "מסותא"]

def words : List String := paragraph6 ++ paragraph7
abbrev exempt (akivaRule ownerKnew : Bool) := !akivaRule || ownerKnew
abbrev tannaimNeeded (firstClauseAkiva secondClauseAkiva : Bool) : Nat := if firstClauseAkiva == secondClauseAkiva then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 19).take 3 = ["רישא", "רבי", "ישמעאל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 3 = ["דא\"ר", "יוחנן", "מאן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 8 = ["אפילו", "יחדו", "נמי", "דמקומה", "הוא", "בעינן", "דעת", "בעלים"]) ∧
    (exempt true k = k ∧ exempt false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 7 = ["מאן", "דמתרגם", "לי", "חבית", "אליבא", "דחד", "תנא"]) ∧
    (tannaimNeeded false true = 2 ∧ tannaimNeeded true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarrelSplitBetweenTwoTannaim
