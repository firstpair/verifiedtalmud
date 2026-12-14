import VerifiedTalmud.Catalog
/-! 18b:1–2. The first flag marks that the yavam has performed ḥalitza or levirate marriage, the second that the brother betrothed her sister. Shmuel rules like Rabbi Yehuda ben Beteira, the Tanna in the mishna-era baraita. The first flag marks an explicit statement, the second a reading that must be explained as an amoraic dispute about Rav. The explicit statement of Shmuel is not set aside for a reconstructed view of Rav. -/
namespace Talmud.WaitUntilTheYavamActs
open Catalog

def paragraph1 : List String := ["שומרת", "יבם", "שקדש", "אחיו", "את", "אחותה", "משום", "ר'", "יהודה", "בן", "בתירה", "אמרו", "אומרים", "לו", "המתן", "עד", "שיעשה", "אחיך", "מעשה", "ואמר", "שמואל", "הלכה", "כר'", "יהודה", "בן", "בתירה"]
def paragraph2 : List String := ["א\"ל", "דאי", "דרב", "מאי", "א\"ל", "קשיא", "דרב", "אדרב", "דלמא", "אמוראי", "נינהו", "ואליבא", "דרב", "כיון", "דאיתמר", "משמיה", "דשמואל", "בהדיא", "ומשמיה", "דרב", "כאמוראי", "לא", "שבקינן", "משמיה", "דשמואל", "בהדיא", "ומוקמינן", "כאמוראי", "ואליבא", "דרב"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayMarrySister (yavamActed brotherBetrothed : Bool) := !brotherBetrothed || yavamActed
abbrev followStatement (explicit viaDispute : Bool) := explicit && !viaDispute

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 8).take 4 = ["יהודה", "בן", "בתירה", "אמרו"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["ואמר", "שמואל"]) else
  if p = «rav» then decide ((words.drop 32).take 2 = ["דרב", "אדרב"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 7 = ["אומרים", "לו", "המתן", "עד", "שיעשה", "אחיך", "מעשה"]) ∧
    (mayMarrySister false true = false ∧ mayMarrySister true true = true ∧ mayMarrySister y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (e d : Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 47).take 7 = ["לא", "שבקינן", "משמיה", "דשמואל", "בהדיא", "ומוקמינן", "כאמוראי"]) ∧
    (followStatement true false = true ∧ followStatement e true = false ∧ followStatement false d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.WaitUntilTheYavamActs
