import VerifiedTalmud.Catalog
/-! 44b:5–6. Rabbi Akiva: betrothal does not take effect with her. The first flag is Rabbi Akiva’s view; the second a union forbidden by a prohibition. For the priesthood, not for the congregation of Israel. The first flag is the priesthood; the second the congregation. -/
namespace Talmud.RemarriedDivorceeAndAkiva
open Catalog

def paragraph5 : List String := ["ועוד", "תניא", "המחזיר", "גרושתו", "והנושא", "חלוצתו", "והנושא", "קרובת", "חלוצתו", "ר\"ע", "אומר", "אין", "לו", "בה", "קדושין", "ואינה", "צריכה", "הימנו", "גט", "והיא", "פסולה", "וולדה", "פסול", "וכופין", "אותו", "להוציא", "וחכ\"א", "יש", "לו", "בה", "קדושין", "וצריכה", "הימנו", "גט", "והיא", "כשרה", "וולדה", "כשר"]
def paragraph6 : List String := ["למאן", "לאו", "לכהונה", "לא", "לקהל", "אי", "הכי", "היא", "כשרה", "למאן", "אילימא", "לקהל", "פשיטא", "משום", "דזניא", "אפסלה", "לקהל", "אלא", "לאו", "לכהונה"]

def words : List String := paragraph5 ++ paragraph6
abbrev betrothalTakes (akiva forbiddenUnion : Bool) : Bool := !(akiva && forbiddenUnion)
abbrev unfitFor (priesthood : Bool) (congregation : Bool) : Bool := priesthood && !congregation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 6 = ["ר\"ע", "אומר", "אין", "לו", "בה", "קדושין"]) ∧
    (betrothalTakes true true = false ∧ betrothalTakes false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 55).take 3 = ["אלא", "לאו", "לכהונה"]) ∧
    (unfitFor true false = true ∧ unfitFor c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RemarriedDivorceeAndAkiva
