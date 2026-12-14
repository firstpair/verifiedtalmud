import VerifiedTalmud.Catalog
/-! 50a:1–2. Amounts are counted in danka, a sixth of a dinar, so twenty-five dinars are 150. Removing a sixth leaves 125, twenty-one dinars less a danka, which overshoots twenty. The same unit. A sixth then a dinar leaves twenty less a danka; a dinar then a sixth of the rest leaves exactly twenty dinars. -/
namespace Talmud.HadrianDinarsForRedemption
open Catalog

def paragraph1 : List String := ["רבי", "יוחנן", "אומר", "דינרא", "הדריינא", "טריינא", "שייפא", "דמזבנא", "בעשרים", "וחמשה", "זוזי", "דל", "מינייהו", "שתותא", "והנך", "לפדיון", "הבן", "הני", "עשרין", "וחד", "נכי", "דנקא", "הוי"]
def paragraph2 : List String := ["אלא", "דל", "שתותא", "וזוזא", "והנך", "לפדיון", "הבן", "אכתי", "עשרין", "נכי", "דנקא", "הוי", "אלא", "דל", "זוזא", "ושתותא", "והנך", "לפדיון", "הבן", "דהוי", "להו", "עשרין", "מתקלי", "במתקלי", "דינרא", "דאינון", "עשרין", "ותמניא", "זוזי", "ופלגי", "ופלגא", "דנקא"]

def words : List String := paragraph1 ++ paragraph2
abbrev sixthOff (dankas : Nat) : Nat := dankas - dankas / 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["רבי", "יוחנן", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 12 = ["דל", "מינייהו", "שתותא", "והנך", "לפדיון", "הבן", "הני", "עשרין", "וחד", "נכי", "דנקא", "הוי"]) ∧
    (sixthOff 150 = 125 ∧ 125 + 1 = 21 * 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 11 = ["אלא", "דל", "זוזא", "ושתותא", "והנך", "לפדיון", "הבן", "דהוי", "להו", "עשרין", "מתקלי"]) ∧
    (sixthOff 150 - 6 = 119 ∧ 119 + 1 = 20 * 6 ∧ sixthOff (150 - 6) = 120 ∧ 120 = 20 * 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HadrianDinarsForRedemption
