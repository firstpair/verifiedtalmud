import VerifiedTalmud.Catalog
/-! 83b:14–15. The record stores the ruling that the husband inherits. This is the first explanation the Gemara tries for Rav’s statement. The first flag marks a right held by Torah law, where a condition against it is void. The second marks a rabbinic right that the Sages reinforced. -/
namespace Talmud.RulingWithoutTheReason
open Catalog

def paragraph14 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "כו':", "אמר", "רב", "הלכה", "כרבן", "שמעון", "בן", "גמליאל", "ולא", "מטעמיה"]
def paragraph15 : List String := ["מאי", "הלכה", "כרבן", "שמעון", "בן", "גמליאל", "ולא", "מטעמיה", "אילימא", "הלכה", "כרשב\"ג", "דאמר", "אם", "מתה", "יירשנה", "ולאו", "מטעמיה", "דאילו", "רשב\"ג", "סבר", "מתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל", "ורב", "סבר", "תנאו", "קיים", "וקסבר", "ירושת", "הבעל", "דרבנן", "וחכמים", "עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה"]

def words : List String := paragraph14 ++ paragraph15
abbrev inherits (p : Person) : Option Bool := if p = «rabban-shimon-b-gamliel-(ii)» ∨ p = «rav» then some true else none
abbrev waiverVoid (toraitic strengthened : Bool) := toraitic || strengthened

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "הלכה"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 7 = ["הלכה", "כרבן", "שמעון", "בן", "גמליאל", "ולא", "מטעמיה"]) ∧
    (inherits «rabban-shimon-b-gamliel-(ii)» = inherits «rav» ∧ inherits «rav» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 50).take 7 = ["וחכמים", "עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה"]) ∧
    (waiverVoid true false = true ∧ waiverVoid false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RulingWithoutTheReason
