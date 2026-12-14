import VerifiedTalmud.Catalog
/-! 23b:1–2. From Abraham, so his descendants Ammon and Moab may not enter the assembly. The flags record the reading of the Torah in synagogues and the teaching of the law in study halls. The homily is Rava’s, or in another version Rabbi Yitzḥak’s, who is not linked. -/
namespace Talmud.LotWhoSeparatedFromAbraham
open Catalog

def paragraph1 : List String := ["ומדינים", "כבריח", "ארמון", "אח", "נפשע", "מקרית", "עוז", "זה", "לוט", "שפירש", "מאברהם", "ומדינים", "כבריח", "ארמון", "שהטיל", "מדינים", "כבריחין", "וארמון", "(דברים", "כג,", "ד)", "לא", "יבא", "עמוני", "ומואבי", "בקהל", "ה'"]
def paragraph2 : List String := ["דרש", "רבא", "ואיתימא", "רבי", "יצחק", "מאי", "דכתיב", "(משלי", "יח,", "א)", "לתאוה", "יבקש", "נפרד", "ובכל", "תושיה", "יתגלע", "לתאוה", "יבקש", "נפרד", "זה", "לוט", "ובכל", "תושיה", "יתגלע", "שנתגלה", "קלונו", "בבתי", "כנסיות", "ובבתי", "מדרשות", "דתנן", "עמוני", "ומואבי", "אסורין", "ואיסורן", "איסור", "עולם"]

def words : List String := paragraph1 ++ paragraph2
abbrev shameRevealed (readInSynagogue taughtInStudyHall : Bool) := readInSynagogue || taughtInStudyHall
def separatedFrom (p : Person) : Person := if p = «lot» then «abraham» else p

def inPassage (p : Person) : Bool :=
  if p = «lot» then decide ((words.drop 7).take 3 = ["זה", "לוט", "שפירש"]) else
  if p = «abraham» then decide ((words.drop 10).take 1 = ["מאברהם"]) else
  if p = «rava» then decide ((words.drop 27).take 2 = ["דרש", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «lot» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["זה", "לוט", "שפירש", "מאברהם"]) ∧
    (separatedFrom «lot» = «abraham») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «lot» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rava» = true ∧
     (words.drop 51).take 6 = ["שנתגלה", "קלונו", "בבתי", "כנסיות", "ובבתי", "מדרשות"]) ∧
    (shameRevealed true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LotWhoSeparatedFromAbraham
