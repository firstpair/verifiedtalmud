import VerifiedTalmud.Catalog
/-! 57a:23. Dimi brings the report through Elazar in the name of Ḥanina. The identities follow the Palestinian amoraic transmission context. Reading backward from the source gives Ḥanina, Elazar and then Dimi. The two speech abbreviations introduce the two cited authorities. -/
namespace Talmud.DimisReportThroughElazar
open Catalog

def words : List String := ["כיוצא", "ביפת", "תואר", "מאי", "היא", "כי", "אתא", "רב", "דימי", "א\"ר", "אלעזר", "א\"ר", "חנינא", "בן", "נח", "שייחד", "שפחה", "לעבדו", "ובא", "עליה", "נהרג", "עליה"]

abbrev chainOfReport : List Person := [«rav-dimi»,«rabbi-elazar-b-pedat»,«rabbi-chanina-b-chama»]

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 7).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 11).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 5).take 8 = ["כי", "אתא", "רב", "דימי", "א\"ר", "אלעזר", "א\"ר", "חנינא"]) ∧
    (chainOfReport.Nodup ∧ chainOfReport.take 2 = [«rav-dimi»,«rabbi-elazar-b-pedat»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 9).take 4 = ["א\"ר", "אלעזר", "א\"ר", "חנינא"]) ∧
    (chainOfReport.reverse = [«rabbi-chanina-b-chama»,«rabbi-elazar-b-pedat»,«rav-dimi»] ∧ words.count "א\"ר" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DimisReportThroughElazar
