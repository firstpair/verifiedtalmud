import VerifiedTalmud.Catalog
/-! 45b:19–20. A heifer that has not drawn the yoke; a blemish does not disqualify it. The first flag is that it drew a yoke; the second that it is blemished. They declare that he did not come to them and was sent away without food, nor did they leave him without escort. The first flag is that he was sent away; the second that he was escorted. -/
namespace Talmud.BrokenNeckHeiferAndTheEldersDeclaration
open Catalog

def paragraph19 : List String := ["מתני׳", "נפטרו", "זקני", "ירושלים", "והלכו", "להן", "זקני", "אותה", "העיר", "מביאין", "עגלת", "בקר", "אשר", "לא", "משכה", "בעול", "ואין", "המום", "פוסל", "בה", "ומורידין", "אותה", "לנחל", "איתן", "איתן", "כמשמעו", "קשה", "אע\"פ", "שאינו", "איתן", "כשר", "ועורפין", "אותה", "בקופיץ", "מאחוריה", "ומקומה", "אסור", "מלזרוע", "ומלעבוד", "ומותר", "לסרוק", "שם", "פשתן", "ולנקר", "שם", "אבנים"]
def paragraph20 : List String := ["זקני", "אותה", "העיר", "רוחצין", "את", "ידיהן", "במים", "במקום", "עריפה", "של", "עגלה", "ואומרים", "(דברים", "כא,", "ז)", "ידינו", "לא", "שפכה", "את", "הדם", "הזה", "ועינינו", "לא", "ראו", "וכי", "על", "דעתינו", "עלתה", "שזקני", "ב\"ד", "שופכי", "דמים", "הן", "אלא", "שלא", "בא", "על", "ידינו", "ופטרנוהו", "(בלא", "מזון)", "ולא", "ראינוהו", "והנחנוהו", "(בלא", "לוייה)"]

def words : List String := paragraph19 ++ paragraph20
abbrev heiferValid (drewYoke blemished : Bool) : Bool := !drewYoke && (blemished || !blemished)
abbrev eldersAnswerable (sentAway escorted : Bool) : Bool := sentAway && !escorted

theorem textualCase (b : Bool) :
    ((words.drop 16).take 4 = ["ואין", "המום", "פוסל", "בה"]) ∧
    (heiferValid false b = true ∧ heiferValid true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    ((words.drop 61).take 6 = ["ידינו", "לא", "שפכה", "את", "הדם", "הזה"]) ∧
    (eldersAnswerable true false = true ∧ eldersAnswerable s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BrokenNeckHeiferAndTheEldersDeclaration
