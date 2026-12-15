import VerifiedTalmud.Catalog
/-! 6a:9–11. The flags mark Rav Huna’s reading and that blood was found; the number is the treatment of the remaining teruma (0 none, 1 set aside going forward, 2 burned). Rav Ḥisda says the check serves only to amend the remaining teruma before her. Rav Huna teaches that the remaining teruma in her hands is burned when the check shows blood, as she examined herself after an interval; the model reads his view as burning, against Rav Ḥisda’s amending. -/
namespace Talmud.RemainingTerumaAfterTheCheck
open Catalog

def paragraph9 : List String := ["תא", "שמע", "רבי", "יהודה", "אומר", "אף", "בשעת", "עברתן", "מלאכול", "בתרומה", "והוינן", "בה", "מאי", "דהוה", "הוה"]
def paragraph10 : List String := ["אמר", "רב", "חסדא", "לא", "נצרכה", "אלא", "לתקן", "שירים", "שבפניה"]
def paragraph11 : List String := ["רב", "הונא", "מתני", "לישרוף", "שירים", "שבידיה", "שבדקה", "עצמה", "כשיעור", "וסת"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev remainderTreatment (ravHunasView bloodFound : Bool) : Nat := if !bloodFound then 0 else if ravHunasView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rav-chisda» then decide ((words.drop 15).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 24).take 3 = ["רב", "הונא", "מתני"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 21).take 3 = ["לתקן", "שירים", "שבפניה"]) ∧
    (remainderTreatment false true = 1 ∧ remainderTreatment v false = 0) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 27).take 3 = ["לישרוף", "שירים", "שבידיה"]) ∧
    (remainderTreatment true true = 2 ∧ remainderTreatment true true ≠ remainderTreatment false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemainingTerumaAfterTheCheck
