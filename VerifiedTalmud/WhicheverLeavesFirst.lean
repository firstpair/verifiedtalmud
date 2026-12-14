import VerifiedTalmud.Catalog
/-! 25a:7–9. The first flag says retroactive clarification (bereira) is accepted, the second that the choice of wife depends on a later event. Rav Yehuda cites the mishna disqualifying “whichever I wish to divorce”, so there is no bereira and such a bill is invalid. The first flag says the sons were registered before the slaughter, the second that this son arrived first. All were registered in advance; the promise only spurred them to mitzvot, so the case proves nothing about bereira. -/
namespace Talmud.WhicheverLeavesFirst
open Catalog

def paragraph7 : List String := ["בעא", "מיניה", "רב", "הושעיא", "מרב", "יהודה", "אמר", "ללבלר", "כתוב", "לאיזו", "שתצא", "בפתח", "תחילה", "מהו", "אמר", "ליה", "תניתוה", "יתר", "מיכן", "אמר", "ללבלר", "כתוב", "לאיזו", "שארצה", "אגרש", "פסול", "לגרש", "בו", "אלמא", "אין", "ברירה"]
def paragraph8 : List String := ["איתיביה", "האומר", "לבניו", "הריני", "שוחט", "את", "הפסח", "על", "מי", "שיעלה", "מכם", "ראשון", "לירושלים", "כיון", "שנכנס", "ראשון", "ראשו", "ורובו", "זכה", "בחלקו", "ומזכה", "את", "אחיו", "עמו"]
def paragraph9 : List String := ["אמר", "ליה", "הושעיא", "ברי", "מה", "ענין", "פסחים", "אצל", "גיטין", "הא", "אתמר", "עלה", "א\"ר", "יוחנן", "כדי", "לזרזן", "במצות"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev validGet (bereira dependsOnFuture : Bool) : Bool := !dependsOnFuture || bereira
abbrev counted (beforeSlaughter firstToArrive : Bool) : Bool := beforeSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 0).take 4 = ["בעא", "מיניה", "רב", "הושעיא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["מרב", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 67).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["כתוב", "לאיזו", "שתצא", "בפתח", "תחילה"]) ∧
    (validGet false true = false ∧ (validGet b d = false ↔ b = false ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 69).take 3 = ["כדי", "לזרזן", "במצות"]) ∧
    (counted true f = true ∧ counted false true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhicheverLeavesFirst
