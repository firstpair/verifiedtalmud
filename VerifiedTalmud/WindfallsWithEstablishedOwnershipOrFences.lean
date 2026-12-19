import VerifiedTalmud.Catalog
/-! 22b:10. Rav Aḥa son of Rava questions Rav Ashi about windfallen dates. With established ownership by minors one cannot rely on the ordinary presumption of abandonment, even if scavengers have access. A protective enclosure removes the scavenger premise independently. The usual presumption fails if either stated obstacle is present. -/
namespace Talmud.WindfallsWithEstablishedOwnershipOrFences
open Catalog

def words : List String := ["מוחזק", "ועומד", "מאי", "כרכתא", "מאי", "אמר", "ליה", "אסירן:"]

def context22bp8 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "וכי", "מאחר", "דאיתותב", "רבא", "הני", "תמרי", "דזיקא", "היכי", "אכלינן", "להו", "אמר", "ליה", "כיון", "דאיכא", "שקצים", "ורמשים", "דקא", "אכלי", "להו", "מעיקרא", "יאושי", "מיאש", "מנייהו"]
def context22bp9 : List String := ["יתמי", "דלאו", "בני", "מחילה", "נינהו", "מאי", "אמר", "ליה", "באגא", "בארעא", "דיתמי", "לא", "מחזקינן"]
def presume (minorKnown fenced : Bool) := !minorKnown && !fenced
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((context22bp8.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((context22bp8.drop 5).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (fence : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["מוחזק", "ועומד", "מאי"] ∧
     (words.drop 5).take 3 = ["אמר", "ליה", "אסירן:"]) ∧
    (((context22bp8.drop 19).take 7 = ["כיון", "דאיכא", "שקצים", "ורמשים", "דקא", "אכלי", "להו"] ∧ (context22bp9.drop 0).take 5 = ["יתמי", "דלאו", "בני", "מחילה", "נינהו"]) ∧ (presume true fence = false ∧ (presume false fence ≠ presume true fence ↔ fence = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases fence <;> decide

theorem consequence (known fence : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 5 = ["כרכתא", "מאי", "אמר", "ליה", "אסירן:"]) ∧
    (((context22bp8.drop 19).take 7 = ["כיון", "דאיכא", "שקצים", "ורמשים", "דקא", "אכלי", "להו"] ∧ (context22bp9.drop 0).take 5 = ["יתמי", "דלאו", "בני", "מחילה", "נינהו"]) ∧ (presume known fence = false ↔ known = true ∨ fence = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases known <;> cases fence <;> decide

end Talmud.WindfallsWithEstablishedOwnershipOrFences
