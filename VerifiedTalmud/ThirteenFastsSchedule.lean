import VerifiedTalmud.Catalog
/-! 15b:3. Add the three groups named in Rabbi Yehoshua’s teaching. Only in the last seven do both the watch and the family on duty complete the fast. -/
namespace Talmud.ThirteenFastsSchedule
open Catalog

def words : List String := ["שלש", "תעניות", "הראשונות", "אנשי", "משמר", "מתענין", "ולא", "משלימין", "ואנשי", "בית", "אב", "לא", "היו", "מתענין", "כלל", "שלש", "שניות", "אנשי", "משמר", "מתענין", "ומשלימין", "ואנשי", "בית", "אב", "מתענין", "ולא", "משלימין", "שבע", "אחרונות", "אלו", "ואלו", "מתענין", "ומשלימין", "דברי", "רבי", "יהושע"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 35).take 1 = ["יהושע"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 3 = ["שלש", "תעניות", "הראשונות"] ∧
     (words.drop 15).take 2 = ["שלש", "שניות"] ∧
     (words.drop 27).take 2 = ["שבע", "אחרונות"]) ∧
    (a = 3 → b = 3 → c = 7 → a + b + c = 13) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 6 = ["שבע", "אחרונות", "אלו", "ואלו", "מתענין", "ומשלימין"]) ∧
    (a = 3 → b = 3 → c = 7 → a + b < c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirteenFastsSchedule
