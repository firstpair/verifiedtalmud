import VerifiedTalmud.Catalog
/-! 3a:1–2, 3a:6. Rav Ashi confines separate status to the six features of the mnemonic. The seventh test is compensation for a missed pilgrimage offering, which the last day permits for the first. On Rabbi Abbahu’s reading requiring one’s own bull and ram, communal ownership fails the comparison with the inauguration even if the length of the occasion matches. -/
namespace Talmud.FestivalStatusAndRitualSeparation
open Catalog

def paragraph1 : List String := ["פז\"ר", "קש\"ב"]
def paragraph2 : List String := ["אבל", "לענין", "תשלומין", "תשלומין", "דראשון", "הוא", "דהא", "תנן", "מי", "שלא", "חג", "ביום", "טוב", "הראשון", "של", "חג", "חוגג", "והולך", "כל", "הרגל", "כולו", "ויום", "טוב", "האחרון", "של", "חג"]
def paragraph6 : List String := ["ואימא", "ראש", "השנה", "דפרישת", "שבעה", "ליום", "אחד", "הוא", "א\"ר", "אבהו", "דנין", "פר", "ואיל", "שלו", "מפר", "ואיל", "שלו", "לאפוקי", "עצרת", "וראש", "השנה", "דציבור", "נינהו", "הניחא", "למ\"ד", "קח", "לך", "משלך"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph6
def context2bp12 : List String := ["רב", "אשי", "אמר", "מי", "איכא", "מידי", "דעיקר", "רגל", "לא", "בעי", "פרישה", "טפל", "דידיה", "בעי", "פרישה", "ואפילו", "למאן", "דאמר", "שמיני", "רגל", "בפני", "עצמו", "הוא", "הני", "מילי", "לענין"]
def context3ap6 : List String := ["ואימא", "ראש", "השנה", "דפרישת", "שבעה", "ליום", "אחד", "הוא", "א\"ר", "אבהו", "דנין", "פר", "ואיל", "שלו", "מפר", "ואיל", "שלו", "לאפוקי", "עצרת", "וראש", "השנה", "דציבור", "נינהו", "הניחא", "למ\"ד", "קח", "לך", "משלך"]
def ownRule (feature : Fin 7) := decide (feature.val < 6)
def parallelGift (bullOwned ramOwned : Bool) := bullOwned && ramOwned
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context2bp12.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-abahu» then decide ((context3ap6.drop 8).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem sixFeatures  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 2 = ["פז\"ר", "קש\"ב"] ∧
     (words.drop 5).take 3 = ["תשלומין", "דראשון", "הוא"]) ∧
    (((context2bp12.drop 18).take 5 = ["שמיני", "רגל", "בפני", "עצמו", "הוא"]) ∧ ((∀ k : Fin 7, ownRule k = false ↔ k.val = 6) ∧ ownRule 5 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem whoseOfferings (b r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 38).take 7 = ["דנין", "פר", "ואיל", "שלו", "מפר", "ואיל", "שלו"]) ∧
    (parallelGift b r = true ↔ b = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.FestivalStatusAndRitualSeparation
