import VerifiedTalmud.Catalog
/-! 46b:2. The proposed penalty would reverse the stated permission in this case. Two parallel comparisons pair vowing with building a private altar and fulfillment with offering upon it. The passage declines to extend the criticism to a bar on remarriage. -/
namespace Talmud.TheProposedDecreeOverVowsAndRemarriage
open Catalog

def words : List String := ["והתירו", "לו", "שיחזירנה:", "פשיטא", "מהו", "דתימא", "ליגזור", "משום", "דר'", "נתן", "דתניא", "ר'", "נתן", "אומר", "הנודר", "כאילו", "בנה", "במה", "והמקיימו", "כאילו", "הקריב", "עליה", "קרבן", "קמ\"ל:"]

abbrev return115 (applyDecree : Bool) := !applyDecree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 11).take 2 = ["ר'", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 3 = ["והתירו", "לו", "שיחזירנה:"] ∧
     (words.drop 4).take 6 = ["מהו", "דתימא", "ליגזור", "משום", "דר'", "נתן"]) ∧
    (return115 true = false ∧ return115 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 11).take 13 = ["ר'", "נתן", "אומר", "הנודר", "כאילו", "בנה", "במה", "והמקיימו", "כאילו", "הקריב", "עליה", "קרבן", "קמ\"ל:"]) ∧
    (words[15]? = some "כאילו" ∧ words[19]? = words[15]? ∧ words[16]? = some "בנה" ∧ words[20]? = some "הקריב") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheProposedDecreeOverVowsAndRemarriage
