import VerifiedTalmud.Catalog
/-! 39b:10. Model two possible routes to presence, mixing and coating. A surface treatment explains presence beyond what mixing alone explains when the coating occurs without mixing. If a substance is present and the surface treatment is excluded, the mixing route remains in this two-route model. The report about one neighbor supplies no universal frequency. -/
namespace Talmud.AbahuAndHaninaDistinguishMixingAndCoating
open Catalog

def words : List String := ["לדברי", "האומר", "זו", "וזו", "אסורה", "זה", "וזה", "מעורבין", "בה", "אמר", "רבי", "אבהו", "משום", "רבי", "חנינא", "בן", "גמליאל", "זקן", "אחד", "היה", "בשכונתנו", "שהיה", "מחליק", "פניה", "בשומן", "חזיר:"]

def possible (mixed coated : Bool) := mixed || coated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 11).take 1 = ["אבהו"]) else
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 14).take 3 = ["חנינא", "בן", "גמליאל"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 5).take 4 = ["זה", "וזה", "מעורבין", "בה"] ∧
     (words.drop 17).take 4 = ["זקן", "אחד", "היה", "בשכונתנו"] ∧
     (words.drop 21).take 5 = ["שהיה", "מחליק", "פניה", "בשומן", "חזיר:"]) ∧
    (possible m c ≠ m ↔ m = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (m c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 9).take 8 = ["אמר", "רבי", "אבהו", "משום", "רבי", "חנינא", "בן", "גמליאל"] ∧
     (words.drop 21).take 3 = ["שהיה", "מחליק", "פניה"]) ∧
    (possible m c = true ∧ c = false ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.AbahuAndHaninaDistinguishMixingAndCoating
