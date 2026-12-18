import VerifiedTalmud.Catalog
/-! 61a:14. At 61a:15 Rav Yehuda reports Shmuel’s rainwater reading and Rav Beivai reports Rabbi Yohanan’s irrigation reading. A stream or either kind of road suffices independently. Combine either road with the other separating features. Count only the decision at this boundary. -/
namespace Talmud.WatercoursesBetweenPeaFields
open Catalog

def words : List String := ["תנן", "התם", "ואלו", "מפסיקין", "לפאה", "הנחל", "והשלולית", "ודרך", "היחיד", "ודרך", "הרבים"]

def context61ap15 : List String := ["מאי", "שלולית", "אמר", "רב", "יהודה", "אמר", "שמואל", "מקום", "שמי", "גשמים", "שוללין", "שם", "רב", "ביבי", "א\"ר", "יוחנן", "אמת", "המים", "שמחלקת", "שלל", "לאגפיה"]
abbrev divides2037 (stream road channel : Bool) := stream || road || channel
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context61ap15.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context61ap15.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-bivi» then decide ((context61ap15.drop 12).take 2 = ["רב", "ביבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context61ap15.drop 14).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (s r a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-bivi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 6 = ["הנחל", "והשלולית", "ודרך", "היחיד", "ודרך", "הרבים"]) ∧
    (divides2037 s r a ≠ divides2037 s r b ↔ s = false ∧ r = false ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> cases a <;> cases b <;> decide

theorem consequence (s p q c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-bivi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["ודרך", "היחיד", "ודרך", "הרבים"]) ∧
    (divides2037 s (p || q) c ≠ divides2037 s q c ↔ p = true ∧ q = false ∧ s = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases q <;> cases c <;> decide

end Talmud.WatercoursesBetweenPeaFields
