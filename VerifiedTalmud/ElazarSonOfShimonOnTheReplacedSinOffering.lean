import VerifiedTalmud.Catalog
/-! 24a:6–8. The flags mark that the replacement was offered before the blemished animal was slaughtered, and his view. Then the first is left to die, its owner having already been atoned for. Perhaps his father’s, who counted five sin offerings left to die, among them one whose owner was atoned for. The Gemara first supposed he follows Rabbi (Yehuda HaNasi). -/
namespace Talmud.ElazarSonOfShimonOnTheReplacedSinOffering
open Catalog

def paragraph6 : List String := ["תנן", "המפריש", "חטאת", "והרי", "היא", "בעלת", "מום", "מוכרה", "ומביא", "אחרת", "תחתיה", "ר\"א", "בר\"ש", "אומר", "אם", "קרבה", "שניה", "קודם", "שנשחטה", "ראשונה", "תמות", "שכבר", "כיפרו", "בעליה"]
def paragraph7 : List String := ["קא", "ס\"ד", "דר'", "אלעזר", "בר\"ש", "כרבי", "סבירא", "ליה", "ואפילו", "באחריות", "נמי"]
def paragraph8 : List String := ["לא", "דלמא", "ר\"א", "בר\"ש", "כאבוה", "סבירא", "ליה", "דאמר", "חמש", "חטאות", "מתות"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev firstDies (secondOfferedFirst elazarView : Bool) : Bool := secondOfferedFirst && elazarView
abbrev dyingSinOfferings : List String := ["offspring", "substitute", "owner died", "owner atoned", "past its year"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 26).take 3 = ["דר'", "אלעזר", "בר\"ש"]) else
  if p = «rabi» then decide ((words.drop 29).take 1 = ["כרבי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 7 = ["אם", "קרבה", "שניה", "קודם", "שנשחטה", "ראשונה", "תמות"]) ∧
    (firstDies true true = true ∧ firstDies false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 36).take 10 = ["דלמא", "ר\"א", "בר\"ש", "כאבוה", "סבירא", "ליה", "דאמר", "חמש", "חטאות", "מתות"]) ∧
    (dyingSinOfferings.length = 5 ∧ "owner atoned" ∈ dyingSinOfferings) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarSonOfShimonOnTheReplacedSinOffering
