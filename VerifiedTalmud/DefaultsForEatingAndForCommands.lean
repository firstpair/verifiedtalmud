import VerifiedTalmud.Catalog
/-! 16a:10, 16a:11. Test the contextual interpretation discussed by Abaye and Rav Ashi against the final appeal to ordinary usage. Represent prior acceptance or refusal only in a conversation involving an invitation. Compare an object designated by vow with an oath to set aside a commandment. In the converse example the oath concerns a bare permitted action. Hold other eligibility conditions fixed. -/
namespace Talmud.DefaultsForEatingAndForCommands
open Catalog

def paragraph10 : List String := ["ואיכא", "לתרוצה", "נמי", "לישנא", "שבועה", "שלא", "אוכל", "שבועה", "דלא", "אכילנא", "קאמר", "אלא", "תנא", "פסקה", "שאוכל", "דאכילנא", "משמע", "ושלא", "אוכל", "לא", "אוכל", "משמע:"]
def paragraph11 : List String := ["מתני׳", "זה", "חומר", "בשבועות", "מבנדרים", "וחומר", "בנדרים", "מבשבועות", "כיצד", "אמר", "קונם", "סוכה", "שאני", "עושה", "לולב", "שאני", "נוטל", "תפילין", "שאני", "מניח", "בנדרים", "אסור", "בשבועות", "מותר", "שאין", "נשבעין", "לעבור", "על", "המצות:"]
def context16ap6 : List String := ["אמר", "אביי", "שאוכל", "שתי", "לשונות", "משמע", "היו", "מסרבין", "בו", "לאכול", "ואמר", "אכילנא", "אכילנא", "ותו", "שבועה", "שאוכל", "דאכילנא", "משמע", "אבל", "אמר", "לא", "אכילנא", "לא", "אכילנא", "ותו", "אמר", "שבועה", "שאוכל", "דלא", "אכילנא", "קאמר"]
def context16ap9 : List String := ["ורב", "אשי", "נאדי", "מן", "טעם", "דאביי", "קסבר", "שלא", "אוכל", "נמי", "משמע", "שתי", "לשונות", "היו", "מסרבין", "בו", "לאכול", "ואמר", "לא", "אכילנא", "לא", "אכילנא", "ואמר", "נמי", "שבועה", "בין", "שאוכל", "בין", "שלא", "אוכל", "הדין", "אכילנא", "משמע", "דאמר"]
def context16bp2 : List String := ["אסיפא", "דאידך", "בבא", "קתני", "שבועה", "שאיני", "ישן", "שאיני", "מדבר", "שאיני", "מהלך", "אסור", "זה", "חומר", "בשבועות", "מבנדרים:"]
def context13bp4 : List String := ["גמ׳", "ורמינהו", "חומר", "בשבועות", "מבנדרים", "ובנדרים", "מבשבועות", "חומר", "בנדרים", "שהנדרים", "חלין", "על", "המצווה", "כברשות", "מה", "שאין", "כן", "בשבועות", "וחומר", "בשבועות", "שהשבועות", "חלות", "על", "דבר", "שיש", "בו", "ממש", "ושאין", "בו", "ממש", "מה", "שאין", "כן", "בנדרים"]
def words : List String := paragraph10 ++ paragraph11

def interpret (invited priorYes positive : Bool) := if invited then priorYes else positive
def effective (oath command tangible : Bool) := if oath then !command else tangible

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context16ap6.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav-ashi» then decide ((context16ap9.drop 0).take 2 = ["ורב", "אשי"]) else
  false

theorem ordinary (i a p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 10 = ["תנא", "פסקה", "שאוכל", "דאכילנא", "משמע", "ושלא", "אוכל", "לא", "אוכל", "משמע:"]) ∧
    (interpret i a p ≠ p ↔ i = true ∧ a ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> cases p <;> decide

theorem directions (c t : Bool) :
    ((context16bp2.drop 4).take 8 = ["שבועה", "שאיני", "ישן", "שאיני", "מדבר", "שאיני", "מהלך", "אסור"] ∧
     (context13bp4.drop 9).take 5 = ["שהנדרים", "חלין", "על", "המצווה", "כברשות"] ∧
     (words.drop 42).take 9 = ["בנדרים", "אסור", "בשבועות", "מותר", "שאין", "נשבעין", "לעבור", "על", "המצות:"]) ∧
    (effective false c t ≠ effective true c t ↔ c = t) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

end Talmud.DefaultsForEatingAndForCommands
