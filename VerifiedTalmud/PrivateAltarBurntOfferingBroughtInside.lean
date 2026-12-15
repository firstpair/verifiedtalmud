import VerifiedTalmud.Catalog
/-! 3a:9. The flags mark that we take Rabbi Elazar’s view and that Rabbah and Rav Yosef disputed the question. What they disputed is obvious to Rabbi Elazar. Rabbah is Rabbah bar Naḥmani, Rav Yosef the son of Ḥiyya, and Rabbi Elazar the Amora ben Pedat. The flags mark that the burnt offering was consecrated for a private altar and that it was brought inside the Temple. That is the case of his statement; its ruling follows on the next page. -/
namespace Talmud.PrivateAltarBurntOfferingBroughtInside
open Catalog

def words : List String := ["והא", "דפליגי", "בה", "רבה", "ורב", "יוסף", "פשיטא", "ליה", "לר'", "אלעזר", "דאמר", "רבי", "אלעזר", "עולת", "במת", "יחיד", "שהכניסה", "לפנים"]

abbrev settledFor (elazarView disputedElsewhere : Bool) : Bool := elazarView && disputedElsewhere
abbrev casePosed (privateAltar broughtInside : Bool) : Bool := privateAltar && broughtInside

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 4).take 2 = ["ורב", "יוסף"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 2 = ["לר'", "אלעזר"]) else
  false

theorem textualCase (e d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 4 = ["פשיטא", "ליה", "לר'", "אלעזר"]) ∧
    (settledFor e d = true ↔ e = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 5 = ["עולת", "במת", "יחיד", "שהכניסה", "לפנים"]) ∧
    (casePosed p b = true ↔ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.PrivateAltarBurntOfferingBroughtInside
