import VerifiedTalmud.Catalog
/-! 45b:8–10. The first flag selects the first view of the Mishnah, which the text attributes to Rabbi Meir only by abbreviation, so he is not linked. The second flag marks a forewarned ox. Rabbi Yehuda exempts the owner of a forewarned ox because the verse counts it as guarded. The third view, that only the knife guards an ox, is quoted but not modeled; its author is abbreviated. -/
namespace Talmud.TiedOxThatBrokeOut
open Catalog

def paragraph8 : List String := ["מתני׳", "קשרו", "בעליו", "במוסרה", "ונעל", "בפניו", "כראוי", "ויצא", "והזיק", "אחד", "תם", "ואחד", "מועד", "חייב", "דברי", "ר\"מ"]
def paragraph9 : List String := ["רבי", "יהודה", "אומר", "תם", "חייב", "ומועד", "פטור", "שנאמר", "(שמות", "כא,", "לו)", "ולא", "ישמרנו", "בעליו", "ושמור", "הוא", "זה"]
def paragraph10 : List String := ["ר\"א", "אומר", "אין", "לו", "שמירה", "אלא", "סכין:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liable (firstView forewarned : Bool) := firstView || !forewarned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["אחד", "תם", "ואחד", "מועד", "חייב"]) ∧
    (liable true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 4 = ["תם", "חייב", "ומועד", "פטור"] ∧
     (words.drop 35).take 5 = ["אין", "לו", "שמירה", "אלא", "סכין:"]) ∧
    (liable false m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TiedOxThatBrokeOut
