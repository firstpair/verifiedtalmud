import VerifiedTalmud.Catalog
/-! 8b:10–11. The flags record that the bed was lifted for inspection and that something was found beneath it. The flags record passing behind the synagogue and the congregation being at prayer. -/
namespace Talmud.BedAndSynagoguePath
open Catalog

def paragraph10 : List String := ["ומשום", "מעשה", "דרב", "פפא", "דרב", "פפא", "אזל", "לגבי", "ארמית", "הוציאה", "לו", "מטה", "אמרה", "לו", "שב", "אמר", "לה", "איני", "יושב", "עד", "שתגביהי", "את", "המטה", "הגביהה", "את", "המטה", "ומצאו", "שם", "תינוק", "מת", "מכאן", "אמרו", "חכמים", "אסור", "לישב", "על", "מטת", "ארמית"]
def paragraph11 : List String := ["ואל", "תעברו", "אחורי", "בית", "הכנסת", "בשעה", "שהצבור", "מתפללין", "מסייע", "ליה", "לרבי", "יהושע", "בן", "לוי", "דאמר", "ר'", "יהושע", "בן", "לוי", "אסור", "לו", "לאדם", "שיעבור", "אחורי", "בית", "הכנסת", "בשעה", "שהצבור", "מתפללין"]

def words : List String := paragraph10 ++ paragraph11
abbrev safe (lifted found : Bool) := lifted && !found
abbrev forbidden (behind praying : Bool) := behind && praying

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 1 = ["פפא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 49).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (l f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 23).take 7 = ["הגביהה", "את", "המטה", "ומצאו", "שם", "תינוק", "מת"]) ∧
    (safe l f = true ↔ l = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem consequence (b p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 57).take 10 = ["אסור", "לו", "לאדם", "שיעבור", "אחורי", "בית", "הכנסת", "בשעה", "שהצבור", "מתפללין"]) ∧
    (forbidden b p = true ↔ b = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.BedAndSynagoguePath
