import VerifiedTalmud.Catalog
/-! 57b:2–3. The first flag marks his view, the second that the mother’s hide is still there. Rabbi Yehoshua is taken as ben Ḥananya, the tanna of the mishna. In his place the dead mother was flayed and her hide put on the living young, which explains the mishna. He has no catalog entry. -/
namespace Talmud.OrphanWrappedInTheHide
open Catalog

def paragraph2 : List String := ["במחוסר", "זמן", "סבר", "לה", "כרבי", "שמעון", "בן", "יהודה", "יתום", "כגון", "שהשלח", "קיים", "ור'", "יהושע", "לטעמיה", "דאמר", "אפילו", "שחט", "את", "אמו", "והשלח", "קיים", "אין", "זה", "יתום"]
def paragraph3 : List String := ["העיד", "רבי", "ישמעאל", "בן", "סתריאל", "מערקת", "לבינה", "לפני", "רבי", "במקומנו", "מפשיטין", "את", "המתה", "ומלבישין", "את", "החי", "אמר", "רבי", "נתגלה", "טעמא", "של", "משנתינו"]

def words : List String := paragraph2 ++ paragraph3
abbrev orphan (likeYehoshua hideExists : Bool) := !(likeYehoshua && hideExists)
abbrev survives (motherDied wrappedInHerHide : Bool) := !motherDied || wrappedInHerHide

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 5).take 3 = ["שמעון", "בן", "יהודה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 13).take 2 = ["יהושע", "לטעמיה"]) else
  if p = «rabi» then decide ((words.drop 32).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 9 = ["אפילו", "שחט", "את", "אמו", "והשלח", "קיים", "אין", "זה", "יתום"]) ∧
    (orphan true true = false ∧ orphan true false = true ∧ orphan false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 34).take 7 = ["במקומנו", "מפשיטין", "את", "המתה", "ומלבישין", "את", "החי"] ∧
     (words.drop 43).take 4 = ["נתגלה", "טעמא", "של", "משנתינו"]) ∧
    (survives true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OrphanWrappedInTheHide
