import VerifiedTalmud.Catalog
/-! 70b:2–4. The High Priest follows the written order: first the service in Leviticus, then the additional offerings in Numbers. The first flag says Rabbi Eliezer’s view is followed, the second that the written order governs. “Besides the morning burnt offering” shows the additional offerings go with the morning daily offering. The first flag says Rabbi Akiva’s view is followed, the second that the verse says “besides the morning burnt offering”. -/
namespace Talmud.MusafWithTheMorningTamid
open Catalog

def paragraph2 : List String := ["מאי", "טעמא", "דרבי", "אליעזר", "עביד", "כדכתיב", "עביד", "ברישא", "דתורת", "כהנים", "והדר", "עביד", "דחומש", "הפקודים"]
def paragraph3 : List String := ["ורבי", "עקיבא", "כדקתני", "טעמא", "(במדבר", "כח,", "כג)", "מלבד", "עולת", "הבקר", "אשר", "לעולת", "התמיד", "אלמא", "מוספין", "עם", "תמיד", "של", "שחר", "עביד", "להו"]
def paragraph4 : List String := ["ורבי", "אליעזר", "האי", "מלבד", "חטאת", "הכפורים", "מאי", "עביד", "ליה", "ההוא", "מיבעי", "ליה", "על", "מה", "שזה", "מכפר", "זה", "מכפר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev leviticusFirst (eliezerView writtenOrder : Bool) : Bool := eliezerView && writtenOrder
abbrev musafWithMorning (akivaView besidesMorning : Bool) : Bool := akivaView && besidesMorning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["דרבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 8 = ["עביד", "ברישא", "דתורת", "כהנים", "והדר", "עביד", "דחומש", "הפקודים"]) ∧
    (leviticusFirst true true = true ∧ leviticusFirst false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 8 = ["אלמא", "מוספין", "עם", "תמיד", "של", "שחר", "עביד", "להו"]) ∧
    (musafWithMorning true true = true ∧ musafWithMorning a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MusafWithTheMorningTamid
