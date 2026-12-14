import VerifiedTalmud.Catalog
/-! 5a:8–9. The flags mark visible damage and that unseen damage counts. Either unseen damage is damage and is already listed, or it is a fine, and fines are not discussed. The flags mark that unseen damage is damage and that he lists it apart. The Gemara suggests he holds unseen damage is not damage, and answers that he lists visible and unseen damage both. -/
namespace Talmud.DamageThatCannotBeSeen
open Catalog

def paragraph8 : List String := ["מה", "נפשך", "אי", "היזק", "שאינו", "ניכר", "שמיה", "היזק", "הא", "תנא", "ליה", "נזק", "אי", "היזק", "שאינו", "ניכר", "לא", "שמיה", "היזק", "הוה", "ליה", "קנסא", "ובקנסא", "לא", "קמיירי"]
def paragraph9 : List String := ["לימא", "קסבר", "ר'", "חייא", "היזק", "שאינו", "ניכר", "לא", "שמיה", "היזק", "דאי", "שמיה", "היזק", "הא", "תנא", "ליה", "נזק", "תנא", "היזקא", "דמינכרא", "ותנא", "היזקא", "דלא", "מינכרא"]

def words : List String := paragraph8 ++ paragraph9
abbrev isDamage (discernible counts : Bool) : Bool := discernible || counts
abbrev listsSeparately (unseenIsDamage : Bool) (taught : Bool) : Bool := taught && !unseenIsDamage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 26).take 3 = ["קסבר", "ר'", "חייא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 10 = ["אי", "היזק", "שאינו", "ניכר", "שמיה", "היזק", "הא", "תנא", "ליה", "נזק"]) ∧
    (isDamage true c = true ∧ isDamage false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 25).take 10 = ["לימא", "קסבר", "ר'", "חייא", "היזק", "שאינו", "ניכר", "לא", "שמיה", "היזק"]) ∧
    (listsSeparately false true = true ∧ listsSeparately true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DamageThatCannotBeSeen
