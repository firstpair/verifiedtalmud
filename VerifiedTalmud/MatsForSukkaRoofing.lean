import VerifiedTalmud.Catalog
/-! 20a:7–8. The first flag follows his report of his father’s view, the second marks a large mat. Both small and large mats may be used, and Rabbi Dosa agreed. The first flag follows Rabbi Dosa; the second marks a mat. He makes them susceptible to corpse impurity, the Rabbis to impurity from treading. -/
namespace Talmud.MatsForSukkaRoofing
open Catalog

def paragraph7 : List String := ["רבי", "ישמעאל", "בר'", "יוסי", "אומר", "משום", "אביו", "אחת", "זו", "ואחת", "זו", "מסככין", "בה", "וכן", "היה", "רבי", "דוסא", "אומר", "כדבריו"]
def paragraph8 : List String := ["תנן", "התם", "כל", "החוצלות", "מטמאין", "טמא", "מת", "דברי", "ר'", "דוסא", "וחכמים", "אומרים", "מדרס"]

def words : List String := paragraph7 ++ paragraph8
abbrev roofingFit (yishmaelView large : Bool) := yishmaelView || !large
abbrev corpseImpure (dosaView isMat : Bool) := dosaView && isMat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 0).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-dosa» then decide ((words.drop 15).take 4 = ["רבי", "דוסא", "אומר", "כדבריו"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 7).take 6 = ["אחת", "זו", "ואחת", "זו", "מסככין", "בה"]) ∧
    (roofingFit true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 21).take 5 = ["כל", "החוצלות", "מטמאין", "טמא", "מת"]) ∧
    (corpseImpure d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MatsForSukkaRoofing
