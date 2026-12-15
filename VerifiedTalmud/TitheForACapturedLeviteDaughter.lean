import VerifiedTalmud.Catalog
/-! 91a:1–2. The mishna needs to teach that the Levite’s daughter, married on false testimony, loses first tithe. The first flag is that she is a Levite’s daughter; the second that she is penalized. The baraita gives tithe to a captive or seduced Levite woman; Rav Sheshet answers that in the mishna’s case it is a penalty. -/
namespace Talmud.TitheForACapturedLeviteDaughter
open Catalog

def paragraph1 : List String := ["פשיטא", "בת", "לוי", "מן", "המעשר", "איצטריכא", "ליה"]
def paragraph2 : List String := ["ובת", "לוי", "מן", "המעשר", "מי", "מיפסלא", "בזנות", "והתני'", "לויה", "שנשבית", "או", "שנבעלה", "בעילת", "זנות", "נותנין", "לה", "מעשר", "ואוכלת", "אמר", "רב", "ששת", "קנסא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev receivesTithe (levite penalized : Bool) := levite && !penalized

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 25).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 1).take 6 = ["בת", "לוי", "מן", "המעשר", "איצטריכא", "ליה"]) ∧
    (receivesTithe l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 21).take 4 = ["נותנין", "לה", "מעשר", "ואוכלת"]) ∧
    (receivesTithe l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TitheForACapturedLeviteDaughter
