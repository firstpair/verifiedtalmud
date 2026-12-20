import VerifiedTalmud.Catalog
/-! 114b:5, 114b:13, 114b:19. The reply looks to the wife’s own prohibition. A bar binding either spouse suffices in the proposed comparison, without settling the independent question about intervening for the husband. Use the two contrasts of quarrel and war in the baseline rule. Do not add Rabbi Yehuda’s separate requirement concerning signs of grief. Rava will distinguish error during war from antagonism. Compare credit for having a safer story available with the possibility of sincere error. Conditional on reporting war, only the former directly addresses deliberate lying. Leave the dilemma open. -/
namespace Talmud.WhoReportsTheWar
open Catalog

def paragraph5 : List String := ["אמאי", "מוציא", "את", "אשתו", "בגט", "תיתיב", "גביה", "קטן", "אוכל", "נבלות", "הוא", "משום", "איסורא", "דידה"]
def paragraph13 : List String := ["גמ׳", "תנא", "שלום", "בינו", "לבינה", "משום", "דקבעי", "למיתני", "קטטה", "בינו", "לבינה", "תנא", "שלום", "בעולם", "משום", "דקבעי", "למיתני", "מלחמה", "בעולם"]
def paragraph19 : List String := ["איבעיא", "להו", "החזיקה", "היא", "מלחמה", "בעולם", "מהו", "מי", "אמרינן", "מה", "לה", "לשקר"]
def context114bp4 : List String := ["מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "חרש", "בעל", "פקחת", "מוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "אסורה", "לעולם"]
def context114bp14 : List String := ["אמר", "רבא", "מאי", "טעמא", "דמלחמה", "משום", "דאמרה", "בדדמי", "סלקא", "דעתא", "בכל", "הני", "דאיקטול", "הוא", "פליט", "אם", "תימצא", "לומר", "כיון", "דשלום", "בינו", "לבינה", "נטרא", "עד", "דחזיא", "זימנין", "דמחו", "ליה", "בגירא", "או", "ברומחא", "וסברא", "ודאי", "מת", "ואיכא", "דעבד", "סמתרי", "וחיה"]
def context114bp12 : List String := ["שלום", "בינו", "לבינה", "ומלחמה", "בעולם", "קטטה", "בינו", "לבינה", "ושלום", "בעולם", "ובאתה", "ואמרה", "מת", "בעלי", "אינה", "נאמנת", "רבי", "יהודה", "אומר", "לעולם", "אינה", "נאמנת", "אלא", "אם", "כן", "באתה", "בוכה", "ובגדיה", "קרועין", "אמרו", "לו", "אחת", "זו", "ואחת", "זו", "תנשא:"]
def context115ap1 : List String := ["דאי", "בעיא", "אמרה", "שלום", "בעולם", "או", "דלמא", "כיון", "דאיחזקה", "אמרה", "בדדמי", "ולא", "אתי", "מה", "לי", "לשקר", "ומרע", "חזקתיה"]
def words : List String := paragraph5 ++ paragraph13 ++ paragraph19

def ordinary (quarrel war : Bool) := !quarrel && !war
def credit (war strategic error : Bool) := !war || (strategic && !error)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context114bp14.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context114bp12.drop 16).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem anotherParty (husband wife : Bool) :
    ((context114bp4.drop 9).take 4 = ["מוציא", "את", "אשתו", "בגט"] ∧
     (words.drop 11).take 3 = ["משום", "איסורא", "דידה"]) ∧
    ((husband || wife) ≠ husband ↔ husband = false ∧ wife = true) := by
  refine ⟨by decide, ?_⟩
  cases husband <;> cases wife <;> decide

theorem pairedContrasts (q w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["קטטה", "בינו", "לבינה"] ∧
     (words.drop 31).take 2 = ["מלחמה", "בעולם"]) ∧
    (ordinary q w = false ↔ q = true ∨ w = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases w <;> decide

theorem mistakeOrLie (strategy error : Bool) :
    (inPassage «rava» = true ∧
     (context115ap1.drop 0).take 5 = ["דאי", "בעיא", "אמרה", "שלום", "בעולם"] ∧
     (context115ap1.drop 7).take 4 = ["כיון", "דאיחזקה", "אמרה", "בדדמי"] ∧
     (words.drop 35).take 5 = ["החזיקה", "היא", "מלחמה", "בעולם", "מהו"]) ∧
    (credit true strategy false ≠ credit true strategy error ↔ strategy = true ∧ error = true) := by
  refine ⟨by decide, ?_⟩
  cases strategy <;> cases error <;> decide

end Talmud.WhoReportsTheWar
