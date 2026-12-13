import VerifiedTalmud.Catalog
/-! 44a:12. Rabbi Nehemiah interprets the approximate number by the standing of Jair son of Manasseh. On a council of seventy-one, the first strict majority is thirty-six. Rabbi Yehuda reads an actual count. A smallest majority of thirty-six, considered by itself, fits either seventy or seventy-one members. -/
namespace Talmud.JairAndThirtySix
open Catalog

def words : List String := ["(יהושע", "ז,", "כג)", "ויציקום", "לפני", "ה'", "אמר", "רב", "נחמן", "בא", "וחבטם", "לפני", "המקום", "אמר", "לפניו", "רבש\"ע", "על", "אלו", "תיהרג", "רובה", "של", "סנהדרין", "דכתיב", "(יהושע", "ז,", "ה)", "ויכו", "מהם", "אנשי", "העי", "כשלשים", "וששה", "איש", "ותניא", "שלשים", "וששה", "ממש", "דברי", "ר'", "יהודה", "אמר", "לו", "ר'", "נחמיה", "וכי", "שלשים", "וששה", "היו", "והלא", "לא", "נאמר", "אלא", "כשלשים", "וששה", "איש", "אלא", "זה", "יאיר", "בן", "מנשה", "ששקול", "כנגד", "רובה", "של", "סנהדרין"]

def majority (n total : Nat) := total < 2*n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 3 = ["יהודה", "אמר", "לו"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 43).take 1 = ["נחמיה"]) else
  if p = «yair-(son-of-menasseh)» then decide ((words.drop 57).take 3 = ["יאיר", "בן", "מנשה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «yair-(son-of-menasseh)» = true ∧
     (words.drop 30).take 3 = ["כשלשים", "וששה", "איש"] ∧
     (words.drop 55).take 10 = ["אלא", "זה", "יאיר", "בן", "מנשה", "ששקול", "כנגד", "רובה", "של", "סנהדרין"]) ∧
    ((majority n 71 ∧ ¬majority (n-1) 71) ↔ n = 36) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem consequence (t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «yair-(son-of-menasseh)» = true ∧
     (words.drop 34).take 3 = ["שלשים", "וששה", "ממש"] ∧
     (words.drop 44).take 4 = ["וכי", "שלשים", "וששה", "היו"]) ∧
    ((majority 36 t ∧ ¬majority 35 t) ↔ t = 70 ∨ t = 71) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

end Talmud.JairAndThirtySix
