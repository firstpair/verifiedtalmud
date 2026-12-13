import VerifiedTalmud.Catalog
/-! 4a:13. Compare the bodies of the two quotations after removing punctuation and vowels. Three complete words are shared in the order of the first verse. The two different forms of rejoicing remain distinct. The second verse reverses the order of the appeal to the son and the word for wisdom. The word for my heart remains last among the shared terms. -/
namespace Talmud.SolomonAndTheTwoAppealsToTheSon
open Catalog

def words : List String := ["ועליו", "אמר", "שלמה", "בחכמתו", "(משלי", "כג,", "טו)", "בני", "אם", "חכם", "לבך", "ישמח", "לבי", "גם", "אני", "ואומר", "(משלי", "כז,", "יא)", "חכם", "בני", "ושמח", "לבי", "ואשיבה", "חורפי", "דבר."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def verses := [(words.drop 7).take 8, (words.drop 19).take 7].map (fun v => v.map letters)
def common := (verses.headD []).filter (fun w => (verses.getLast?.getD []).contains w)

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 2).take 1 = ["שלמה"]) else
  false

theorem textualCase  :
    (inPassage «king-solomon» = true ∧
     (words.drop 7).take 4 = ["בני", "אם", "חכם", "לבך"] ∧
     (words.drop 19).take 4 = ["חכם", "בני", "ושמח", "לבי"]) ∧
    (common = ["בני","חכם","לבי"].map String.toList) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     (words.drop 11).take 4 = ["ישמח", "לבי", "גם", "אני"] ∧
     (words.drop 19).take 4 = ["חכם", "בני", "ושמח", "לבי"] ∧
     (words.drop 23).take 3 = ["ואשיבה", "חורפי", "דבר."]) ∧
    (((verses.getLast?.getD []).filter (fun w => common.contains w)) = ["חכם","בני","לבי"].map String.toList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SolomonAndTheTwoAppealsToTheSon
