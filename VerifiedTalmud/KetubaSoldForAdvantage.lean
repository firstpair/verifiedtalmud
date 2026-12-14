import VerifiedTalmud.Catalog
/-! 85b:10. The woman sold her ketuba for a present payment; she was divorced and died, so the claim passed to her daughter. The flags mark the divorce and the death. Rav Naḥman (bar Ya’akov) wishes she were advised; the continuation shows the advice is to forgo the claim, which defeats the buyers. The flags mark the sold rights and the heir’s forgoing. -/
namespace Talmud.KetubaSoldForAdvantage
open Catalog

def words : List String := ["קריבתיה", "דרב", "נחמן", "זבינתה", "לכתובתה", "בטובת", "הנאה", "איגרשה", "ושכיבה", "אתו", "קא", "תבעי", "לה", "לברתה", "אמר", "להו", "רב", "נחמן", "ליכא", "דליסבא", "לה", "עצה"]

abbrev claimPasses (divorced died : Bool) := divorced && died
abbrev buyerCollects (soldRights heirForgoes : Bool) := soldRights && !heirForgoes

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 4 = ["אמר", "להו", "רב", "נחמן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 4 = ["זבינתה", "לכתובתה", "בטובת", "הנאה"]) ∧
    (claimPasses true d = d ∧ claimPasses false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 4 = ["ליכא", "דליסבא", "לה", "עצה"]) ∧
    (buyerCollects true f = !f ∧ buyerCollects false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.KetubaSoldForAdvantage
