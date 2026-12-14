import VerifiedTalmud.Catalog
/-! 15b:5. Restrict the redeemer to a listed relative or an unrelated third party. The two opinions give opposite answers on freedom. Compare the two authorities on potentially different redeemers. Agreement requires switching between the two classes. -/
namespace Talmud.GalileanAkivaRedemption
open Catalog

def words : List String := ["ומאן", "תנא", "דפליג", "עליה", "דרבי", "ר'", "יוסי", "הגלילי", "ור\"ע", "דתניא", "(ויקרא", "כה,", "נד)", "לא", "יגאל", "באלה", "ר'", "יוסי", "הגלילי", "אומר", "באלה", "לשחרור", "בשאר", "כל", "אדם", "לשעבוד", "ר\"ע", "אומר", "באלה", "לשעבוד", "בשאר", "כל", "אדם", "לשחרור"]

def releaseUnder (p : Person) (relative : Bool) : Bool := if p = «rabbi-yose-hagelili» then relative else if p = «rabbi-akiva» then !relative else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 7).take 1 = ["הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 9 = ["יוסי", "הגלילי", "אומר", "באלה", "לשחרור", "בשאר", "כל", "אדם", "לשעבוד"] ∧
     (words.drop 26).take 8 = ["ר\"ע", "אומר", "באלה", "לשעבוד", "בשאר", "כל", "אדם", "לשחרור"]) ∧
    (releaseUnder «rabbi-yose-hagelili» r = !releaseUnder «rabbi-akiva» r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 2 = ["באלה", "לשחרור"] ∧
     (words.drop 30).take 4 = ["בשאר", "כל", "אדם", "לשחרור"]) ∧
    (releaseUnder «rabbi-yose-hagelili» a = releaseUnder «rabbi-akiva» b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GalileanAkivaRedemption
