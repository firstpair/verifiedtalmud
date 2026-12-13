import VerifiedTalmud.Catalog
/-! 65b:6–7. The passage deals with legal impurity. When the order is known, both readings classify by which sign preceded the other. Use Rav Yehudah’s reading of Rabbi Yehoshua as ruling pure in doubt. The opinions differ exactly when the order is unknown. -/
namespace Talmud.BlemishOrderAndDoubt
open Catalog

def paragraph6 : List String := ["אלא", "כי", "איתמר", "דרב", "יהודה", "אמר", "רב", "אהא", "איתמר", "אם", "בהרת", "קדמה", "לשער", "לבן", "טמא", "ואם", "שער", "לבן", "קודם", "לבהרת", "טהור", "ספק", "טמא", "ור'", "יהושע", "אמר", "כיהה"]
def paragraph7 : List String := ["מאי", "כיהה", "אמר", "רב", "יהודה", "כיהה", "וטהור", "ודילמא", "כיהה", "וטמא", "אמר", "רב", "יהודה", "אמר", "רב", "אמר", "קרא", "לטהרו", "או", "לטמאו", "הואיל", "ופתח", "בו", "הכתוב", "בטהרה", "תחילה:"]

def words : List String := paragraph6 ++ paragraph7
def impure (doubtStrict known spotFirst : Bool) := if known then spotFirst else doubtStrict

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 30).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 24).take 1 = ["יהושע"]) else
  false

theorem textualCase (strict first : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 6 = ["אם", "בהרת", "קדמה", "לשער", "לבן", "טמא"] ∧
     (words.drop 15).take 6 = ["ואם", "שער", "לבן", "קודם", "לבהרת", "טהור"]) ∧
    (impure strict true first = true ↔ first = true) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> cases first <;> decide

theorem consequence (known first : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 21).take 2 = ["ספק", "טמא"] ∧
     (words.drop 32).take 2 = ["כיהה", "וטהור"] ∧
     (words.drop 47).take 5 = ["הואיל", "ופתח", "בו", "הכתוב", "בטהרה"]) ∧
    (impure true known first ≠ impure false known first ↔ known = false) := by
  refine ⟨by decide, ?_⟩
  cases known <;> cases first <;> decide

end Talmud.BlemishOrderAndDoubt
