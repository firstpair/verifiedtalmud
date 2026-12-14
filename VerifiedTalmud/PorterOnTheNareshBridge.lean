import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 93b:10–11. The first flag marks a paid bailee, the second their view against Rabba’s. Wages pay for extra protection. The first flag marks animals taken across together, the second that one pushed another into the water. He should have taken them across one at a time. -/
namespace Talmud.PorterOnTheNareshBridge
open Catalog

def paragraph10 : List String := ["רב", "חסדא", "ורבה", "בר", "רב", "הונא", "לא", "סבירא", "להו", "הא", "דרבה", "דאמרי", "להכי", "יהבי", "לך", "אגרא", "לנטורי", "לי", "נטירותא", "יתירתא"]
def paragraph11 : List String := ["בר", "אדא", "סבולאה", "הוי", "קא", "מעבר", "חיותא", "אגמלא", "דנרש", "דחפה", "חדא", "לחברתה", "ושדיתה", "במיא", "אתא", "לקמיה", "דרב", "פפא", "חייביה", "אמר", "ליה", "מאי", "הוה", "לי", "למעבד", "א\"ל", "אבעי", "לך", "לעבורי", "חדא", "חדא", "א\"ל", "ידעת", "ביה", "בבר", "אחתיך", "דמצי", "למעבר", "חדא", "חדא", "א\"ל", "כבר", "צווחו", "קמאי", "דקמך", "ולא", "איכא", "דאשגח", "בהו"]

def words : List String := paragraph10 ++ paragraph11
abbrev mustGuardExtra (paid hisdaView : Bool) := paid && hisdaView
abbrev porterLiable (crossedTogether pushed : Bool) := crossedTogether && pushed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["רב", "חסדא", "ורבה"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 2).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 2 = ["הא", "דרבה"]) else
  if p = «bar-adda-the-porter» then decide ((words.drop 20).take 3 = ["בר", "אדא", "סבולאה"]) else
  if p = «rav-pappa» then decide ((words.drop 35).take 3 = ["לקמיה", "דרב", "פפא"]) else
  false

theorem textualCase (p h : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «bar-adda-the-porter» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 8 = ["להכי", "יהבי", "לך", "אגרא", "לנטורי", "לי", "נטירותא", "יתירתא"]) ∧
    (mustGuardExtra p h = true ↔ (p = true ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «bar-adda-the-porter» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 46).take 5 = ["אבעי", "לך", "לעבורי", "חדא", "חדא"]) ∧
    (porterLiable true true = true ∧ porterLiable false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PorterOnTheNareshBridge
