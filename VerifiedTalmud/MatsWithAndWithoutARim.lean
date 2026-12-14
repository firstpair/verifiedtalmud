import VerifiedTalmud.Catalog
/-! 20b:2–4. All mats contract corpse impurity, and in his view not impurity by treading. The first flag follows Rabbi Dosa; the second that the mat is used for sitting. The Rabbis say they contract treading impurity as well, when they are used for sitting. -/
namespace Talmud.MatsWithAndWithoutARim
open Catalog

def paragraph2 : List String := ["אמר", "מר", "כל", "החוצלות", "מטמאין", "טמא", "מת", "דברי", "ר'", "דוסא", "והתניא", "וכן", "היה", "רבי", "דוסא", "אומר", "כדבריו"]
def paragraph3 : List String := ["לא", "קשיא", "הא", "דאית", "ליה", "גדנפא", "הא", "דלית", "ליה", "גדנפא"]
def paragraph4 : List String := ["מיתיבי", "חוצלות", "של", "שעם", "ושל", "גמי", "ושל", "שק", "ושל", "ספירא", "מטמא", "טמא", "מת", "דברי", "ר'", "דוסא", "וחכ\"א", "אף", "מדרס"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev treadingImpure (dosaView forSitting : Bool) := !dosaView && forSitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 7).take 3 = ["דברי", "ר'", "דוסא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 2).take 8 = ["כל", "החוצלות", "מטמאין", "טמא", "מת", "דברי", "ר'", "דוסא"]) ∧
    (treadingImpure true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 43).take 3 = ["וחכ\"א", "אף", "מדרס"]) ∧
    (treadingImpure false true = true ∧ treadingImpure d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MatsWithAndWithoutARim
