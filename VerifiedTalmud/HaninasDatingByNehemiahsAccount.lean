import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 123b:13. Distinguish the reporting sage from Nehemiah and his father Hacaliah. Record the closing report from the named book without independently dating the Mishnah. -/
namespace Talmud.HaninasDatingByNehemiahsAccount
open Catalog

def words : List String := ["אמר", "ר'", "חנינא)", "בימי", "נחמיה", "בן", "חכליה", "נשנית", "משנה", "זו", "דכתיב", "(נחמיה", "יג,", "טו)", "בימים", "ההמה", "ראיתי", "ביהודה", "דורכים", "גתות", "בשבת", "ומביאים", "הערימות"]

abbrev report := («rabbi-chanina-b-chama»,«nehemiah»,«hacaliah»)
abbrev evidence := words.reverse.take 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 1 = ["חנינא)"]) else
  if p = «nehemiah» then decide ((words.drop 4).take 1 = ["נחמיה"]) else
  if p = «hacaliah» then decide ((words.drop 6).take 1 = ["חכליה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «nehemiah» = true ∧
     inPassage «hacaliah» = true ∧
     (words.drop 0).take 10 = ["אמר", "ר'", "חנינא)", "בימי", "נחמיה", "בן", "חכליה", "נשנית", "משנה", "זו"]) ∧
    (report.1 = «rabbi-chanina-b-chama» ∧ report.2 = («nehemiah»,«hacaliah») ∧ «nehemiah» ≠ «hacaliah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «nehemiah» = true ∧
     inPassage «hacaliah» = true ∧
     (words.drop 10).take 4 = ["דכתיב", "(נחמיה", "יג,", "טו)"] ∧
     (words.drop 18).take 5 = ["דורכים", "גתות", "בשבת", "ומביאים", "הערימות"]) ∧
    (evidence.reverse.take 3 = ["דורכים","גתות","בשבת"] ∧ report.2.1 = «nehemiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaninasDatingByNehemiahsAccount
