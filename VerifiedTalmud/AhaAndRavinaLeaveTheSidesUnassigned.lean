import VerifiedTalmud.Catalog
/-! 11a:19. Restrict the comparison to appetite and deliberate defiance. Only defiance changes the designation between readings. The passage leaves the individual assignments unspecified. With the appetite alternative still possible, both readings allow the designation. It forces the broader reading only if defiance is established independently. -/
namespace Talmud.AhaAndRavinaLeaveTheSidesUnassigned
open Catalog

def words : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "לתאבון", "מומר", "להכעיס", "צדוקי", "וחד", "אמר", "להכעיס", "נמי", "מומר", "אלא", "איזהו", "צדוקי", "כל", "העובד", "עבודת", "כוכבים", "מיתיבי", "אכל", "פרעוש", "אחד", "או", "יתוש", "אחד", "ה\"ז", "מומר", "והא", "הכא", "דלהכעיס", "הוא", "וקא", "קרי", "ליה", "מומר", "התם", "דאמר", "אטעום", "טעם", "דאיסורא:"]

def calledMumar (broad defiant : Bool) := !defiant || broad

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 2).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((words.drop 4).take 1 = ["ורבינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 6 = ["חד", "אמר", "לתאבון", "מומר", "להכעיס", "צדוקי"] ∧
     (words.drop 11).take 5 = ["וחד", "אמר", "להכעיס", "נמי", "מומר"]) ∧
    (calledMumar true d ≠ calledMumar false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b d : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 36).take 4 = ["וקא", "קרי", "ליה", "מומר"] ∧
     (words.drop 42).take 3 = ["אטעום", "טעם", "דאיסורא:"]) ∧
    ((calledMumar b d = true ∧ b = false) ↔ b = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.AhaAndRavinaLeaveTheSidesUnassigned
