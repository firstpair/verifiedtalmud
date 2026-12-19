import VerifiedTalmud.Catalog
/-! 16a:4–5. A great man. Not slander. -/
namespace Talmud.SummonsBeforeGreatMan
open Catalog

def paragraph4 : List String := ["לקמי", "גברא", "רבה", "דכתיב", "(במדבר", "טז,", "טז)", "לפני", "ה'", "את", "ופלניא", "דכתיב", "אתה", "והם", "ואהרן", "דקבעינן", "זימנא", "דכתיב", "מחר", "זימנא", "בתר", "זימנא", "דכתיב", "(ירמיהו", "מו,", "יז)", "קראו", "שם", "פרעה", "מלך", "מצרים", "שאון", "העביר", "המועד"]
def paragraph5 : List String := ["ומנלן", "דאי", "מתפקר", "בשליחא", "דבי", "דינא", "ואתי", "ואמר", "לא", "מיתחזי", "כלישנא", "בישא", "דכתיב", "(במדבר", "טז,", "יד)", "העיני", "האנשים", "ההם", "תנקר"]

def words : List String := paragraph4 ++ paragraph5
abbrev summons4651 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["לקמי", "גברא", "רבה"]) ∧
    (summons4651 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 50).take 4 = ["העיני", "האנשים", "ההם", "תנקר"]) ∧
    (summons4651 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SummonsBeforeGreatMan
