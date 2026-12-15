import VerifiedTalmud.Catalog
/-! 35b:3–4. The first flag marks a first tanna who credits priest-shepherds employed by an Israelite, the second Rabbi Meir’s disqualification. If the first tanna credits them, Rabbi Meir adds something by disqualifying one suspected about the matter. The flags are as before. If the first tanna already disqualifies them, Rabbi Meir adds nothing; he says the same as the first tanna. -/
namespace Talmud.PriestShepherdsAndRabbiMeir
open Catalog

def paragraph3 : List String := ["בשלמא", "למ\"ד", "רועי", "ישראל", "והן", "כהנים", "נאמנין", "היינו", "דאתא", "ר\"מ", "למימר", "החשוד", "על", "הדבר", "לא", "דנו", "ולא", "מעידו"]
def paragraph4 : List String := ["אלא", "למ\"ד", "רועי", "כהנים", "בי", "ישראל", "אין", "נאמנין", "מאי", "אתא", "ר\"מ", "לאשמועינן", "היינו", "ת\"ק"]

def words : List String := paragraph3 ++ paragraph4
abbrev meirTeachesNew (firstTannaCredits meirDisqualifies : Bool) : Bool := firstTannaCredits && meirDisqualifies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 8).take 2 = ["דאתא", "ר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 7 = ["החשוד", "על", "הדבר", "לא", "דנו", "ולא", "מעידו"]) ∧
    (meirTeachesNew true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 4 = ["מאי", "אתא", "ר\"מ", "לאשמועינן"]) ∧
    (meirTeachesNew false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PriestShepherdsAndRabbiMeir
