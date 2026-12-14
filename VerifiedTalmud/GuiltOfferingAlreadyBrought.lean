import VerifiedTalmud.Catalog
/-! 59a:15. No: on Rav Pappa’s view the priest leaves it on the altar overnight. The first flag marks Rav Pappa’s view, the second a guilt offering already brought. The case is one whose guilt offering was already brought. -/
namespace Talmud.GuiltOfferingAlreadyBrought
open Catalog

def words : List String := ["והאיכא", "אשם", "בשלמא", "לרב", "פפא", "היינו", "דמלין", "לה", "אלא", "לרב", "חסדא", "מאי", "איכא", "למימר", "אמרי", "שקרב", "אשמו"]

abbrev resolved (followsPappa ashamBrought : Bool) := followsPappa || ashamBrought

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["לרב", "פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 6 = ["בשלמא", "לרב", "פפא", "היינו", "דמלין", "לה"]) ∧
    (resolved true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 14).take 3 = ["אמרי", "שקרב", "אשמו"]) ∧
    (resolved false a = a ∧ (resolved p a = false ↔ (p = false ∧ a = false))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.GuiltOfferingAlreadyBrought
