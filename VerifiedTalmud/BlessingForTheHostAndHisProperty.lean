import VerifiedTalmud.Catalog
/-! 46a:5–6. The flags mark the wish for this world and for the World-to-Come. The blessing asks that he be shamed in neither. The flags mark the base blessing and the added wish that his property prosper. Rabbi’s version has both. -/
namespace Talmud.BlessingForTheHostAndHisProperty
open Catalog

def paragraph5 : List String := ["מאי", "מברך", "יהי", "רצון", "שלא", "יבוש", "בעל", "הבית", "בעולם", "הזה", "ולא", "יכלם", "לעולם", "הבא"]
def paragraph6 : List String := ["ורבי", "מוסיף", "בה", "דברים", "ויצלח", "מאד", "בכל", "נכסיו", "ויהיו", "נכסיו", "ונכסינו", "מוצלחים", "וקרובים", "לעיר", "ואל", "ישלוט", "שטן", "לא", "במעשי", "ידיו", "ולא", "במעשי", "ידינו", "ואל", "יזדקר", "לא", "לפניו", "ולא", "לפנינו", "שום", "דבר", "הרהור", "חטא", "ועבירה", "ועון", "מעתה", "ועד", "עולם:"]

def words : List String := paragraph5 ++ paragraph6
abbrev guestBlessing (thisWorld nextWorld : Bool) : Bool := thisWorld && nextWorld
abbrev rabiAddition (baseBlessing propertyAdded : Bool) : Bool := baseBlessing && propertyAdded

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 14).take 2 = ["ורבי", "מוסיף"]) else
  false

theorem textualCase (t n : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 6 = ["שלא", "יבוש", "בעל", "הבית", "בעולם", "הזה"]) ∧
    (guestBlessing t n = true ↔ t = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

theorem consequence (b p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 4 = ["ויצלח", "מאד", "בכל", "נכסיו"]) ∧
    (rabiAddition b p = true ↔ b = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.BlessingForTheHostAndHisProperty
