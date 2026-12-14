import VerifiedTalmud.Catalog
/-! 116a:3–4. The flags mark tartness, recalling the apple of Rabbi Levi, and thickness, recalling the clay of Rabbi Yoḥanan. Rabbi Elazar son of Rabbi Tzadok is not modeled because of namesakes. The baraita pairs spices with straw and ḥaroset with clay. -/
namespace Talmud.HarosetAppleAndClay
open Catalog

def paragraph3 : List String := ["רבי", "אלעזר", "בר'", "צדוק", "אומר", "מצוה", "וכו':", "מאי", "מצוה", "רבי", "לוי", "אומר", "זכר", "לתפוח", "ור'", "יוחנן", "אומר", "זכר", "לטיט", "אמר", "אביי", "הלכך", "צריך", "לקהוייה", "וצריך", "לסמוכיה", "לקהוייה", "זכר", "לתפוח", "וצריך", "לסמוכיה", "זכר", "לטיט"]
def paragraph4 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "תבלין", "זכר", "לתבן", "חרוסת", "זכר", "לטיט", "אמר", "רבי", "אלעזר", "בר'", "צדוק", "כך", "היו", "אומרים", "תגרי", "חרך", "שבירושלים", "בואו", "וטלו", "לכם", "תבלין", "למצוה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev abayeRequires (tart thick : Bool) := tart && thick

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 10).take 1 = ["לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  false

theorem textualCase (t k : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 4 = ["צריך", "לקהוייה", "וצריך", "לסמוכיה"]) ∧
    (abayeRequires t k = true ↔ t = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 37).take 6 = ["תבלין", "זכר", "לתבן", "חרוסת", "זכר", "לטיט"]) ∧
    (c = 2 → c - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HarosetAppleAndClay
