import VerifiedTalmud.Catalog
/-! 16a:2. Track only the consequence of listeners taking advantage of the host in this example. Assume the guest speaks publicly and separate others hearing him from their subsequent exploitation. -/
namespace Talmud.WhenPublicPraiseBurdensTheHost
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "מאי", "דכתיב", "(משלי", "כז,", "יד)", "מברך", "רעהו", "בקול", "גדול", "בבוקר", "השכם", "קללה", "תחשב", "לו", "כגון", "דמיקלע", "לאושפיזא", "וטרחו", "קמיה", "שפיר", "למחר", "נפיק", "יתיב", "בשוקא", "ואמר", "רחמנא", "ניברכיה", "לפלניא", "דהכי", "טרח", "קמאי", "ושמעין", "אינשי", "ואזלין", "ואנסין", "ליה"]

abbrev hostBurden (publicPraise heard exploitation : Bool) := publicPraise && heard && exploitation

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"] ∧
     (words.drop 10).take 9 = ["מברך", "רעהו", "בקול", "גדול", "בבוקר", "השכם", "קללה", "תחשב", "לו"]) ∧
    (hostBurden true h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h e : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 36).take 5 = ["ושמעין", "אינשי", "ואזלין", "ואנסין", "ליה"]) ∧
    (hostBurden true h e = true ↔ h = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.WhenPublicPraiseBurdensTheHost
