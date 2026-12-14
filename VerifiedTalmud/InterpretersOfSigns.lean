import VerifiedTalmud.Catalog
/-! 104b:15. Number the phrases of the verse from zero in the order expounded. Manasseh is read literally. The model records the identifications of the interpreters without endorsing their conclusion. -/
namespace Talmud.InterpretersOfSigns
open Catalog

def words : List String := ["דורשי", "רשומות", "היו", "אומרים", "כולן", "באין", "לעולם", "הבא", "שנאמר", "(תהלים", "ס,", "ט)", "לי", "גלעד", "ולי", "מנשה", "ואפרים", "מעוז", "ראשי", "יהודה", "מחוקקי", "מואב", "סיר", "רחצי", "על", "אדום", "אשליך", "נעלי", "עלי", "פלשת", "התרועעי", "לי", "גלעד", "(ולי", "מנשה)", "זה", "אחאב", "שנפל", "ברמות", "גלעד", "מנשה", "כמשמעו", "אפרים", "מעוז", "ראשי", "זה", "ירבעם", "דקאתי", "מאפרים", "יהודה", "מחוקקי", "זה", "אחיתופל"]

abbrev reading (n : Nat) : Option Person := if n = 0 then some «ahab» else if n = 1 then some «menasseh-(king-of-judah)» else if n = 2 then some «yerovam-(son-of-nebat)» else if n = 3 then some «achitofel» else none

def inPassage (p : Person) : Bool :=
  if p = «ahab» then decide ((words.drop 36).take 1 = ["אחאב"]) else
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 15).take 1 = ["מנשה"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 46).take 1 = ["ירבעם"]) else
  if p = «achitofel» then decide ((words.drop 52).take 1 = ["אחיתופל"]) else
  false

theorem textualCase  :
    (inPassage «ahab» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 35).take 5 = ["זה", "אחאב", "שנפל", "ברמות", "גלעד"]) ∧
    (reading 0 = some «ahab») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ahab» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 45).take 4 = ["זה", "ירבעם", "דקאתי", "מאפרים"] ∧
     (words.drop 49).take 4 = ["יהודה", "מחוקקי", "זה", "אחיתופל"]) ∧
    (reading 1 = some «menasseh-(king-of-judah)» ∧ reading 2 = some «yerovam-(son-of-nebat)» ∧ reading 3 = some «achitofel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterpretersOfSigns
