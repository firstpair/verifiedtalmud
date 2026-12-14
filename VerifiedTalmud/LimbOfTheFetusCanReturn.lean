import VerifiedTalmud.Catalog
/-! 73a:17–18. The flags mark the mother’s slaughter and a limb that can be put back. The fetus’s limb can go back into the womb; the hanging limb cannot. The flags mark something that is part of the animal’s own body and its slaughter. Slaughter purifies its own body, but need not purify the fetus, which is not its body. -/
namespace Talmud.LimbOfTheFetusCanReturn
open Catalog

def paragraph17 : List String := ["א\"ר", "יוסי", "בר'", "חנינא", "מ\"ט", "דר'", "יוחנן", "אליבא", "דרבנן", "האי", "אית", "ליה", "תקנתא", "בחזרה", "והא", "לית", "ליה", "תקנתא", "בחזרה"]
def paragraph18 : List String := ["מיתיבי", "אמר", "להם", "ר'", "מאיר", "לא", "אם", "טיהרה", "שחיטת", "טרפה", "אותה", "ואת", "האבר", "המדולדל", "בה", "דבר", "שגופה", "תטהר", "את", "העובר", "דבר", "שאינו", "גופה"]

def words : List String := paragraph17 ++ paragraph18
abbrev fetusLimbPure (slaughtered canReturn : Bool) := slaughtered && canReturn
abbrev meirPurifies (ownBody slaughtered : Bool) := ownBody && slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 5 = ["האי", "אית", "ליה", "תקנתא", "בחזרה"]) ∧
    (fetusLimbPure true true = true ∧ fetusLimbPure s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 39).take 3 = ["דבר", "שאינו", "גופה"]) ∧
    (meirPurifies true true = true ∧ meirPurifies false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LimbOfTheFetusCanReturn
