import VerifiedTalmud.Catalog
/-! 87b:5–6. Israel are called the children of the three who were tested. Count the Torah, heaven and earth, the Temple and Israel once each. -/
namespace Talmud.FourAcquisitions
open Catalog

def paragraph5 : List String := ["א\"ל", "הקב\"ה", "ומה", "אתה", "שאשתך", "זונה", "ובניך", "[בני]", "זנונים", "ואין", "אתה", "יודע", "אם", "שלך", "הן", "אם", "של", "אחרים", "הן", "כך", "ישראל", "שהן", "בני", "בני", "בחוני", "בני", "אברהם", "יצחק", "ויעקב", "אחד", "מארבעה", "קנינין", "שקניתי", "בעולמי"]
def paragraph6 : List String := ["תורה", "קנין", "אחד", "דכתיב", "(משלי", "ח,", "כב)", "ה'", "קנני", "ראשית", "דרכו", "שמים", "וארץ", "קנין", "אחד", "דכתיב", "(בראשית", "יד,", "יט)", "קונה", "שמים", "וארץ", "בית", "המקדש", "קנין", "אחד", "דכתיב", "(תהלים", "עח,", "נד)", "הר", "זה", "קנתה", "ימינו", "ישראל", "קנין", "אחד", "דכתיב", "(שמות", "טו,", "טז)", "עם", "זו", "קנית", "ואתה", "אמרת", "העבירם", "באומה", "אחרת"]

def words : List String := paragraph5 ++ paragraph6
abbrev acquisitions (torah heavenAndEarth temple israel : Nat) : Nat := torah + heavenAndEarth + temple + israel

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 26).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 27).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 28).take 1 = ["ויעקב"]) else
  false

theorem textualCase (a i j : Nat) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 25).take 4 = ["בני", "אברהם", "יצחק", "ויעקב"]) ∧
    (a = 1 → i = 1 → j = 1 → a + i + j = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 34).take 3 = ["תורה", "קנין", "אחד"]) ∧
    (acquisitions 1 1 1 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourAcquisitions
