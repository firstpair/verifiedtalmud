import VerifiedTalmud.Catalog
/-! 9b:21. A true flag marks treatment applied limb by limb. The neighbour applied it all at once and his daughter died. A true flag marks a household that drinks beer, as Rav Naḥman says of Rav Bivi and denies of his own. -/
namespace Talmud.BiviDaughterTreatment
open Catalog

def words : List String := ["רב", "ביבי", "הוה", "ליה", "ברתא", "טפלה", "אבר", "אבר", "שקל", "בה", "ד'", "מאה", "זוזי", "הוה", "ההוא", "כותי", "בשבבותיה", "דה\"ל", "ברתא", "טפלה", "בחד", "זמנא", "ומתה", "אמר", "קטלא", "ביבי", "לברתי", "אמר", "רב", "נחמן", "רב", "ביבי", "דשתי", "שיכרא", "בעיין", "בנתיה", "טפלא", "אנן", "דלא", "שתינן", "שיכרא", "לא", "בעיין", "בנתין", "טפלא:"]

abbrev survived (gradual : Bool) := gradual
abbrev needsTreatment (drinksBeer : Bool) := drinksBeer

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 0).take 2 = ["רב", "ביבי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 1 = ["נחמן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 3 = ["טפלה", "אבר", "אבר"] ∧
     (words.drop 20).take 3 = ["בחד", "זמנא", "ומתה"]) ∧
    (survived a ≠ survived b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 30).take 7 = ["רב", "ביבי", "דשתי", "שיכרא", "בעיין", "בנתיה", "טפלא"]) ∧
    (needsTreatment b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BiviDaughterTreatment
