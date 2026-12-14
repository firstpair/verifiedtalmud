import VerifiedTalmud.Catalog
/-! 58a:6. Let p be one part in a common measure. The identification with the later Rabbi Yehuda ben Beteira rests on his placement beside Rabbi Yehuda and Rabban Shimon ben Gamliel. Read the doubling of Rabban Shimon ben Gamliel as twice the stated amount in the same measure. -/
namespace Talmud.TerumaShareForBride
open Catalog

def words : List String := ["רבי", "יהודה", "בן", "בתירא", "אומר", "נותנין", "לה", "שתי", "ידות", "של", "תרומה", "ואחת", "של", "חולין", "רבי", "יהודה", "אומר", "נותן", "לה", "הכל", "תרומה", "והיא", "מוכרת", "ולוקחת", "בדמים", "חולין", "רבן", "שמעון", "בן", "גמליאל", "אומר", "כל", "מקום", "שהוזכרה", "תרומה", "נותנין", "לה", "כפלים", "בחולין"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(ii)» then decide ((words.drop 1).take 3 = ["יהודה", "בן", "בתירא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 4 = ["רבי", "יהודה", "אומר", "נותן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 27).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (t h p : Nat) :
    (inPassage «rabbi-yehudah-b-betera-(ii)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 7 = ["שתי", "ידות", "של", "תרומה", "ואחת", "של", "חולין"]) ∧
    (t = 2*p → h = p → t + h = 3*p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x t : Nat) :
    (inPassage «rabbi-yehudah-b-betera-(ii)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 35).take 4 = ["נותנין", "לה", "כפלים", "בחולין"]) ∧
    (x = 2*t → x - t = t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TerumaShareForBride
