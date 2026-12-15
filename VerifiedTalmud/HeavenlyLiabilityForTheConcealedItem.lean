import VerifiedTalmud.Catalog
/-! 56a:13–15. The first flag marks liability in a human court, the second liability by the laws of Heaven. One who breaches a fence that stood before another’s animal is exempt in court but liable by the laws of Heaven; the Gemara adds that one might have exempted him even in Heaven because the wall was about to fall. For Rav Ashi the ruling concerns a concealed item set on fire. The first flag marks judgment by the laws of Heaven, the second that he pleads he covered the item to protect it. The plea does not free him in Heaven, while a human court does not hold him liable. -/
namespace Talmud.HeavenlyLiabilityForTheConcealedItem
open Catalog

def paragraph13 : List String := ["הפורץ", "גדר", "בפני", "בהמת", "חבירו", "מהו", "דתימא", "כיון", "דלמסתריה", "קאי", "מה", "עביד", "בדיני", "שמים", "נמי", "לא", "ליחייב", "קמ\"ל"]
def paragraph14 : List String := ["הכופף", "קמתו", "של", "חבירו", "נמי", "מהו", "דתימא", "לימא", "מי", "הוה", "ידענא", "דאתיא", "רוח", "שאינה", "מצויה", "ובדיני", "שמים", "נמי", "לא", "ליחייב", "קמ\"ל"]
def paragraph15 : List String := ["ולרב", "אשי", "דאמר", "נמי", "טמון", "איתמר", "מהו", "דתימא", "אנא", "כסויי", "כסיתיה", "ניהלך", "ובדיני", "שמים", "נמי", "לא", "ליחייב", "קמ\"ל"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev heavenOnly (humanLiable heavenLiable : Bool) : Bool := !humanLiable && heavenLiable
abbrev liableIn (heaven pleadsCover : Bool) : Bool := heaven

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 39).take 2 = ["ולרב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["הפורץ", "גדר", "בפני", "בהמת", "חבירו"]) ∧
    (heavenOnly false true = true ∧ heavenOnly true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 45).take 6 = ["מהו", "דתימא", "אנא", "כסויי", "כסיתיה", "ניהלך"]) ∧
    (liableIn true p = true ∧ liableIn false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HeavenlyLiabilityForTheConcealedItem
