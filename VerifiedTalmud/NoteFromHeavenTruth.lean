import VerifiedTalmud.Catalog
/-! 69b:6–7. The explanation is attributed to Rav, and by another version to Rabbi Yoḥanan. A note fell from heaven with the word truth written on it. The flags mark the note and its word. -/
namespace Talmud.NoteFromHeavenTruth
open Catalog

def paragraph6 : List String := ["(נחמיה", "ט,", "ד)", "ויצעקו", "אל", "ה'", "אלהים", "בקול", "גדול", "מאי", "אמור", "אמר", "רב", "ואיתימא", "ר'", "יוחנן", "בייא", "בייא", "היינו", "האי", "דאחרביה", "למקדשא", "וקליה", "להיכליה", "וקטלינהו", "לכולהו", "צדיקי", "ואגלינהו", "לישראל", "מארעהון", "ועדיין", "מרקד", "בינן", "כלום", "יהבתיה", "לן", "אלא", "לקבולי", "ביה", "אגרא", "לא", "איהו", "בעינן", "ולא", "אגריה", "בעינן"]
def paragraph7 : List String := ["נפל", "להו", "פיתקא", "מרקיעא", "דהוה", "כתב", "בה", "אמת"]

def words : List String := paragraph6 ++ paragraph7
abbrev speaker (otherVersion : Bool) : Person := if otherVersion then «rabbi-yochanan-b-napacha» else «rav»
abbrev answered (noteFell saysTruth : Bool) := noteFell && saysTruth

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "ואיתימא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 3 = ["יוחנן", "בייא", "בייא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 3 = ["אמר", "רב", "ואיתימא"]) ∧
    (speaker false = «rav» ∧ speaker true = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 46).take 8 = ["נפל", "להו", "פיתקא", "מרקיעא", "דהוה", "כתב", "בה", "אמת"]) ∧
    (answered n t = true ↔ n = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases t <;> decide

end Talmud.NoteFromHeavenTruth
