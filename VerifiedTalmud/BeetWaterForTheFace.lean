import VerifiedTalmud.Catalog
/-! 134a:1. Rava leaves the sons of Manyomei the doctor Shmuel’s cure at 133b:18. Sores follow washing the face without drying it well. Washing extensively in beet water prevents the sores whether or not the face is dried. -/
namespace Talmud.BeetWaterForTheFace
open Catalog

def words : List String := ["חספניתא", "מאי", "תקנתיה", "לימשי", "טובא", "במיא", "דסילקא:"]

def context133bp18 : List String := ["דרשה", "רבא", "במחוזא", "קרעינהו", "בני", "מניומי", "אסיא", "למנייהו", "אמר", "להו", "שבקי", "לכו", "חדא", "דאמר", "שמואל", "האי", "מאן", "דמשי", "אפיה", "ולא", "נגיב", "טובא", "נקטרו", "ליה"]
abbrev sores2163 (washed dried beet : Bool) := washed && !dried && !beet
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context133bp18.drop 1).take 1 = ["רבא"]) else
  if p = «manyomei-the-doctor» then decide ((context133bp18.drop 5).take 1 = ["מניומי"]) else
  if p = «shmuel-(amora)» then decide ((context133bp18.drop 14).take 1 = ["שמואל"]) else
  false

theorem textualCase (w d b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «manyomei-the-doctor» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["חספניתא", "מאי", "תקנתיה"]) ∧
    (sores2163 w d b = true ↔ w = true ∧ d = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> cases b <;> decide

theorem consequence (w d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «manyomei-the-doctor» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["לימשי", "טובא", "במיא", "דסילקא:"]) ∧
    (sores2163 w d true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.BeetWaterForTheFace
