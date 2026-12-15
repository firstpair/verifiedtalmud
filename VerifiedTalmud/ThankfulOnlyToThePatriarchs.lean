import VerifiedTalmud.Catalog
/-! 53a:15–16. Credit me for making You known in the world. The first flag is making God known; the second being the first to do so. Credit goes only to Abraham, Isaac and Jacob, who made Him known first. -/
namespace Talmud.ThankfulOnlyToThePatriarchs
open Catalog

def paragraph15 : List String := ["חזייה", "דהוה", "עכירא", "דעתיה", "פתח", "ואמר", "(תהלים", "טז,", "ב)", "אמרת", "לה'", "אדני", "אתה", "טובתי", "בל", "עליך", "אמרה", "כנסת", "ישראל", "לפני", "הקדוש", "ברוך", "הוא", "רבונו", "של", "עולם", "החזק", "לי", "טובה", "שהודעתיך", "בעולם"]
def paragraph16 : List String := ["אמר", "לה", "טובתי", "בל", "עליך", "איני", "מחזיק", "טובה", "אלא", "לאברהם", "יצחק", "ויעקב", "שהודיעוני", "תחלה", "בעולם", "שנאמר", "(תהלים", "טז,", "ג)", "לקדושים", "אשר", "בארץ", "המה", "ואדירי", "כל", "חפצי", "בם"]

def words : List String := paragraph15 ++ paragraph16
abbrev credited (madeKnown wasFirst : Bool) := madeKnown && wasFirst

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 40).take 1 = ["לאברהם"]) else
  if p = «isaac» then decide ((words.drop 41).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 42).take 1 = ["ויעקב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 26).take 5 = ["החזק", "לי", "טובה", "שהודעתיך", "בעולם"]) ∧
    (credited m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 36).take 10 = ["איני", "מחזיק", "טובה", "אלא", "לאברהם", "יצחק", "ויעקב", "שהודיעוני", "תחלה", "בעולם"]) ∧
    (credited true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThankfulOnlyToThePatriarchs
