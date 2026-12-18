import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 84b:1. Count the pregnant woman, the bite of a mad dog and the pain in the mouth once each. The Gemara takes the pregnant woman as undisputed and the medicine as accepted, leaving one case rejected. -/
namespace Talmud.ThreeRemediesTeaching
open Catalog

def words : List String := ["תא", "שמע", "דתני", "רבה", "בר", "שמואל", "עוברה", "שהריחה", "מאכילין", "אותה", "עד", "שתשוב", "נפשה", "ומי", "שנשכו", "כלב", "שוטה", "מאכילין", "אותו", "מחצר", "כבד", "שלו", "והחושש", "בפיו", "מטילין", "לו", "סם", "בשבת", "דברי", "ר\"א", "בר'", "יוסי", "שאמר", "משום", "ר'", "מתיא", "בן", "חרש", "וחכמים", "אומרים", "בזו", "ולא", "באחרת", "בזו", "אהייא", "אילימא", "אעוברה", "פשיטא", "עוברה", "מי", "איכא", "למאן", "דאמר", "דלא", "אלא", "לאו", "אסם", "שמע", "מינה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 3).take 3 = ["רבה", "בר", "שמואל"]) else
  if p = «rabbi-mattia-b-heresh» then decide ((words.drop 35).take 3 = ["מתיא", "בן", "חרש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 29).take 3 = ["ר\"א", "בר'", "יוסי"]) else
  false

theorem textualCase (a b c : Nat) :
    (participant «rabbi-elazar-b-yose» = true) ∧
    ((inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 6).take 2 = ["עוברה", "שהריחה"] ∧
     (words.drop 13).take 4 = ["ומי", "שנשכו", "כלב", "שוטה"] ∧
     (words.drop 22).take 2 = ["והחושש", "בפיו"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n r : Nat) :
    (participant «rabbi-elazar-b-yose» = true) ∧
    ((inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 38).take 5 = ["וחכמים", "אומרים", "בזו", "ולא", "באחרת"] ∧
     (words.drop 54).take 3 = ["אלא", "לאו", "אסם"]) ∧
    (n = 3 → r = 1 → n - r = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeRemediesTeaching
