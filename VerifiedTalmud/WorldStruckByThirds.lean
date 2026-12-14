import VerifiedTalmud.Catalog
/-! 59b:8–9. Let w be a crop and t a third of it. The flags record acting for his own honor, for his family’s honor, and for the honor of Heaven. The speaker is cited in the source by an abbreviation and is not linked. -/
namespace Talmud.WorldStruckByThirds
open Catalog

def paragraph8 : List String := ["זלגו", "עיניו", "דמעות", "לקה", "העולם", "שליש", "בזיתים", "ושליש", "בחטים", "ושליש", "בשעורים", "ויש", "אומרים", "אף", "בצק", "שבידי", "אשה", "טפח", "תנא", "אך", "גדול", "היה", "באותו", "היום", "שבכל", "מקום", "שנתן", "בו", "עיניו", "ר\"א", "נשרף"]
def paragraph9 : List String := ["ואף", "ר\"ג", "היה", "בא", "בספינה", "עמד", "עליו", "נחשול", "לטבעו", "אמר", "כמדומה", "לי", "שאין", "זה", "אלא", "בשביל", "ר\"א", "בן", "הורקנוס", "עמד", "על", "רגליו", "ואמר", "רבונו", "של", "עולם", "גלוי", "וידוע", "לפניך", "שלא", "לכבודי", "עשיתי", "ולא", "לכבוד", "בית", "אבא", "עשיתי", "אלא", "לכבודך", "שלא", "ירבו", "מחלוקות", "בישראל", "נח", "הים", "מזעפו"]

def words : List String := paragraph8 ++ paragraph9
abbrev forHeaven (own family heaven : Bool) := !own && !family && heaven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 48).take 2 = ["בן", "הורקנוס"]) else
  false

theorem textualCase (t w : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 6 = ["שליש", "בזיתים", "ושליש", "בחטים", "ושליש", "בשעורים"]) ∧
    (t * 3 = w → t + t + t = w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o f h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 60).take 10 = ["שלא", "לכבודי", "עשיתי", "ולא", "לכבוד", "בית", "אבא", "עשיתי", "אלא", "לכבודך"]) ∧
    (forHeaven o f h = true ↔ o = false ∧ f = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> cases h <;> decide

end Talmud.WorldStruckByThirds
