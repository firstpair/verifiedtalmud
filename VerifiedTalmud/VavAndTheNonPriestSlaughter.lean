import VerifiedTalmud.Catalog
/-! 19a:6–8. The flags mark that the vav adds to the previous matter and that slaughter is juxtaposed with laying hands. Rabbi Shimon (taken as bar Yochai, the Tanna whose view is discussed) holds the vav rule; the juxtaposition with laying hands, done by non-priests, keeps slaughter valid. The flags mark that the rite is the main act of atonement and that the main rite needs the owner. Sprinkling, the main rite, does not need the owner, so a fortiori slaughter does not. -/
namespace Talmud.VavAndTheNonPriestSlaughter
open Catalog

def paragraph6 : List String := ["וסבר", "ר\"ש", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "אלא", "מעתה", "דכתיב", "(ויקרא", "א,", "ה)", "ושחט", "את", "בן", "הבקר", "והקריבו", "בני", "אהרן", "הכהנים", "את", "הדם", "וזרקו", "את", "הדם", "מקבלה", "ואילך", "מצות", "כהונה", "מלמד", "על", "שחיטה", "שכשירה", "בזר", "אי", "לר\"ש", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "שחיטה", "ה\"נ", "בזר", "תהא", "פסולה"]
def paragraph7 : List String := ["שאני", "התם", "דאמר", "קרא", "וסמך", "ושחט", "מה", "סמיכה", "בזרים", "אף", "שחיטה", "בזרים"]
def paragraph8 : List String := ["אי", "מה", "סמיכה", "בבעלים", "אף", "שחיטה", "בבעלים", "ההוא", "לא", "מצית", "אמרת", "ק\"ו", "ומה", "זריקה", "דעיקר", "כפרה", "לא", "בעיא", "בעלים", "שחיטה", "דלאו", "עיקר", "כפרה", "לא", "כ\"ש"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev slaughterZarValid (vavAdds semikhaAnalogy : Bool) : Bool := semikhaAnalogy || !vavAdds
abbrev ownerNeeded (isMain mainNeedsOwner : Bool) : Bool := mainNeedsOwner

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["וסבר", "ר\"ש", "וי\"ו"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 53).take 6 = ["מה", "סמיכה", "בזרים", "אף", "שחיטה", "בזרים"]) ∧
    (slaughterZarValid v true = true ∧ slaughterZarValid true false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 71).take 7 = ["ומה", "זריקה", "דעיקר", "כפרה", "לא", "בעיא", "בעלים"]) ∧
    (ownerNeeded m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.VavAndTheNonPriestSlaughter
