import VerifiedTalmud.Catalog
/-! 33b:4–5. Word 0 is “your brothers”, 1 “that hate you”, 2 “that cast you out”; the flag marks those who tremble at His word. Those are the Torah scholars; the brothers are masters of Bible, the haters masters of Mishna, the outcasts ignoramuses. The first flag marks the Jewish people, the second a Torah scholar. Idol worshippers will be ashamed and all Israel, scholars or not, will rejoice. -/
namespace Talmud.BrothersHatersAndOstracizers
open Catalog

def paragraph4 : List String := ["דרש", "ר'", "יהודה", "בר'", "אלעאי", "מאי", "דכתיב", "(ישעיהו", "סו,", "ה)", "שמעו", "דבר", "ה'", "החרדים", "אל", "דברו", "אלו", "תלמידי", "חכמים", "[אמרו]", "אחיכם", "אלו", "בעלי", "מקרא", "שנאיכם", "אלו", "בעלי", "משנה", "מנדיכם", "אלו", "עמי", "הארץ"]
def paragraph5 : List String := ["שמא", "תאמר", "פסק", "סברם", "ובטל", "סיכוים", "ת\"ל", "ונראה", "בשמחתכם", "שמא", "תאמר", "ישראל", "יבושו", "תלמוד", "לומר", "והם", "יבושו", "עובדי", "כוכבים", "יבושו", "וישראל", "ישמחו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev groupOf (word : Nat) (scholar : Bool) : String := if scholar then "Torah scholars" else match word with | 0 => "masters of Bible" | 1 => "masters of Mishna" | _ => "ignoramuses"
abbrev ashamed (isIsrael scholar : Bool) : Bool := !isIsrael

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 4 = ["אחיכם", "אלו", "בעלי", "מקרא"]) ∧
    (groupOf 0 false = "masters of Bible" ∧ groupOf 1 false = "masters of Mishna" ∧ groupOf 2 false = "ignoramuses" ∧ groupOf 0 true = "Torah scholars") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 4 = ["עובדי", "כוכבים", "יבושו", "וישראל"]) ∧
    (ashamed true s = false ∧ ashamed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BrothersHatersAndOstracizers
