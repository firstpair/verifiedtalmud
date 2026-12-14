import VerifiedTalmud.Catalog
/-! 3a:2–3. On Rav Ashi’s account the case concerns the small rooms of a sukka that also had a large room. The first flag marks that her sons sat with her in the small rooms, the second that the elders said nothing. The Rabbis hold that her sons sat in the proper sukka and she sat apart for modesty, so the silence proves nothing; Rabbi Yehuda holds that the sons sat with her. -/
namespace Talmud.QueenInTheSmallRooms
open Catalog

def paragraph2 : List String := ["וכי", "דרכה", "של", "מלכה", "לישב", "בסוכה", "העשויה", "קיטוניות", "קיטוניות", "אמר", "רב", "אשי", "לא", "נצרכה", "אלא", "לקיטוניות", "שבה"]
def paragraph3 : List String := ["רבנן", "סברי", "בניה", "בסוכה", "מעליא", "הוו", "יתבי", "ואיהי", "יתבה", "בקיטוניות", "משום", "צניעותא", "ומשום", "הכי", "לא", "אמרי", "לה", "דבר", "ור'", "יהודה", "סבר", "בניה", "גבה", "הוו", "יתבי", "ואפ\"ה", "לא", "אמרי", "לה", "דבר"]

def words : List String := paragraph2 ++ paragraph3
abbrev silenceProves (sonsWithHer saidNothing : Bool) := sonsWithHer && saidNothing

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 5 = ["לא", "נצרכה", "אלא", "לקיטוניות", "שבה"]) ∧
    (silenceProves w s = true ↔ (w = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 19).take 10 = ["בניה", "בסוכה", "מעליא", "הוו", "יתבי", "ואיהי", "יתבה", "בקיטוניות", "משום", "צניעותא"]) ∧
    (silenceProves false true = false ∧ silenceProves true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QueenInTheSmallRooms
