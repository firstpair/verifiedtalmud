import VerifiedTalmud.Catalog
/-! 58a:1–2. Rabbi Yonatan presents the bull’s blood and the goat’s blood separately; Rabbi Yoshiya cites “once” and mixes them. Rabbi Yonatan here is the Tanna, colleague of Rabbi Yoshiya. Once and not twice from the bull’s blood, and once and not twice from the goat’s. -/
namespace Talmud.BloodOfTheBullAndTheGoat
open Catalog

def paragraph1 : List String := ["רבי", "יונתן", "אומר", "מזה", "בפני", "עצמו", "ומזה", "בפני", "עצמו", "אמר", "לו", "רבי", "יאשיה", "והלא", "כבר", "נאמר", "אחת"]
def paragraph2 : List String := ["אמר", "לו", "רבי", "יונתן", "והלא", "כבר", "נאמר", "מדם", "הפר", "ומדם", "השעיר", "אם", "כן", "למה", "נאמר", "אחת", "לומר", "לך", "אחת", "ולא", "שתים", "מדם", "הפר", "אחת", "ולא", "שתים", "מדם", "השעיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev presentations (sage : Person) (bloods : Nat) : Nat := if sage = «rabbi-yonatan» then bloods else 1
abbrev perBlood (once : Bool) (n : Nat) : Nat := if once then 1 else n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 0).take 2 = ["רבי", "יונתן"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 11).take 2 = ["רבי", "יאשיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 3).take 6 = ["מזה", "בפני", "עצמו", "ומזה", "בפני", "עצמו"]) ∧
    (presentations «rabbi-yonatan» 2 = 2 ∧ presentations «rabbi-yoshiah» 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 35).take 5 = ["אחת", "ולא", "שתים", "מדם", "הפר"]) ∧
    (perBlood true 2 = 1 ∧ perBlood false 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodOfTheBullAndTheGoat
