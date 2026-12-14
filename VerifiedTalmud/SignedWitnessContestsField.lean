import VerifiedTalmud.Catalog
/-! 109a:12–14. The first flag selects the Sages’ view against Admon. The last flag marks one who signed as a judge certifying the deed. Abaye limits the dispute to a witness, relying on the teaching of Rabbi Ḥiyya about what witnesses and judges read. -/
namespace Talmud.SignedWitnessContestsField
open Catalog

def paragraph12 : List String := ["מתני׳", "העורר", "על", "השדה", "והוא", "חתום", "עליה", "בעד", "אדמון", "אומר", "השני", "נוח", "לי", "והראשון", "קשה", "הימנו"]
def paragraph13 : List String := ["וחכמים", "אומרים", "איבד", "את", "זכותו", "עשאה", "סימן", "לאחר", "איבד", "את", "זכותו:"]
def paragraph14 : List String := ["גמ׳", "אמר", "אביי", "לא", "שנו", "אלא", "עד", "אבל", "דיין", "לא", "איבד", "את", "זכותו", "דתני", "ר'", "חייא", "אין", "העדים", "חותמין", "על", "השטר", "אלא", "א\"כ", "קראוהו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev lostRight (sagesView signed asJudge : Bool) := sagesView && signed && !asJudge

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 8).take 1 = ["אדמון"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["אביי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 42).take 1 = ["חייא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «admon» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 16).take 5 = ["וחכמים", "אומרים", "איבד", "את", "זכותו"]) ∧
    (lostRight false s false = false ∧ (lostRight true s false = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v s : Bool) :
    (inPassage «admon» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 34).take 6 = ["אבל", "דיין", "לא", "איבד", "את", "זכותו"]) ∧
    (lostRight v s true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.SignedWitnessContestsField
