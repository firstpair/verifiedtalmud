import VerifiedTalmud.Catalog
/-! 18a:18–19. The first flag marks that the ruling follows Rabbi, who requires a provisional guilt offering even for a doubt about a single item; the second marks that only one item remained when he ate. The first eater, who faced two items, is liable by law on every view. Under Rabbi the second eater would be liable by law, not merely as a safeguard. Rav Ashi’s answer begins at the end of the paragraph. -/
namespace Talmud.SecondEaterNotByLaw
open Catalog

def paragraph18 : List String := ["שתיהן", "בשוגג", "שניהן", "חייבין", "השני", "לא", "מן", "הדין", "אלא", "שאם", "אתה", "אומר", "פטור", "קבעת", "את", "הראשונה", "בחטאת"]
def paragraph19 : List String := ["ומנו", "אי", "רבי", "מן", "הדין", "ומן", "הדין", "הוא", "אי", "רבנן", "משום", "דלא", "נקבע", "ראשון", "בחטאת", "נימא", "ליה", "לשני", "אייתי", "חולין", "לעזרה", "אמר", "רב", "אשי"]

def words : List String := paragraph18 ++ paragraph19
abbrev byLaw (followsRabbi singleItem : Bool) : Bool := !singleItem || followsRabbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 19).take 1 = ["רבי"]) else
  if p = «rav-ashi» then decide ((words.drop 39).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 8 = ["שתיהן", "בשוגג", "שניהן", "חייבין", "השני", "לא", "מן", "הדין"]) ∧
    (byLaw false true = false ∧ byLaw false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 7 = ["אי", "רבי", "מן", "הדין", "ומן", "הדין", "הוא"]) ∧
    (byLaw true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondEaterNotByLaw
