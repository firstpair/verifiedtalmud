import VerifiedTalmud.Catalog
/-! 127a:14. The list names six deeds. Rav Yehuda bar Sheila, who transmits it, has no catalog entry and is not modeled. Treat principal and fruits as separate amounts in one unit. -/
namespace Talmud.SixDeedsPrincipal
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "בר", "שילא", "א\"ר", "אסי", "א\"ר", "יוחנן", "ששה", "דברים", "אדם", "אוכל", "פירותיהן", "בעולם", "הזה", "והקרן", "קיימת", "לו", "לעולם", "הבא", "ואלו", "הן", "הכנסת", "אורחין", "וביקור", "חולים", "ועיון", "תפלה", "והשכמת", "בית", "המדרש", "והמגדל", "בניו", "לתלמוד", "תורה", "והדן", "את", "חברו", "לכף", "זכות"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 6).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 7 = ["ששה", "דברים", "אדם", "אוכל", "פירותיהן", "בעולם", "הזה"]) ∧
    (a + b = 6 → a = 3 → b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k f : Nat) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 5 = ["והקרן", "קיימת", "לו", "לעולם", "הבא"]) ∧
    ((k + f) - f = k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SixDeedsPrincipal
