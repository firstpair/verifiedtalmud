import VerifiedTalmud.Catalog
/-! 106b:3–4. The first flag marks that the figure is Balaam, the second that the exposition is derogatory. Of all those who have no share in the World-to-Come, only Balaam may be expounded to his discredit. The first flag marks the time before Doeg strayed, the second that God sat worried (doeg) lest he stray; after he strayed God said “woe” (vay), the spelling Doyeg. -/
namespace Talmud.DoegWrittenTwoWays
open Catalog

def paragraph3 : List String := ["א\"ל", "מר", "בריה", "דרבינא", "לבריה", "בכולהו", "לא", "תפיש", "למדרש", "לבר", "מבלעם", "הרשע", "דכמה", "דמשכחת", "ביה", "דרוש", "ביה"]
def paragraph4 : List String := ["כתיב", "דואג", "וכתיב", "דוייג", "אמר", "ר'", "יוחנן", "בתחילה", "יושב", "הקב\"ה", "ודואג", "שמא", "יצא", "זה", "לתרבות", "רעה", "לאחר", "שיצא", "אמר", "ווי", "שיצא", "זה"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayExpound (isBalaam derogatory : Bool) : Bool := isBalaam || !derogatory
abbrev writtenDoeg (beforeStraying worried : Bool) : Bool := beforeStraying && worried

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 1).take 3 = ["מר", "בריה", "דרבינא"]) else
  if p = «balaam» then decide ((words.drop 10).take 1 = ["מבלעם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 3 = ["אמר", "ר'", "יוחנן"]) else
  if p = «doeg» then decide ((words.drop 17).take 2 = ["כתיב", "דואג"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «balaam» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «doeg» = true ∧
     (words.drop 9).take 3 = ["לבר", "מבלעם", "הרשע"]) ∧
    (mayExpound false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «balaam» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «doeg» = true ∧
     (words.drop 24).take 2 = ["בתחילה", "יושב"]) ∧
    (writtenDoeg true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DoegWrittenTwoWays
