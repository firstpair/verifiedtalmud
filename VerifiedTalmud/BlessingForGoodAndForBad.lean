import VerifiedTalmud.Catalog
/-! 60b:10–11. The first flag marks salvation, the second trouble; the Name is called upon in both. The first flag marks what the Lord gave, the second what He took; the Name is blessed for either. -/
namespace Talmud.BlessingForGoodAndForBad
open Catalog

def paragraph10 : List String := ["רבי", "תנחום", "אמר", "מהכא", "(תהלים", "קטז,", "יג)", "כוס", "ישועות", "אשא", "ובשם", "ה'", "אקרא", "צרה", "ויגון", "אמצא", "ובשם", "ה'", "אקרא"]
def paragraph11 : List String := ["ורבנן", "אמרי", "מהכא", "(איוב", "א,", "כא)", "ה'", "נתן", "וה'", "לקח", "יהי", "שם", "ה'", "מבורך"]

def words : List String := paragraph10 ++ paragraph11
abbrev callsTheName (salvation trouble : Bool) := salvation || trouble
abbrev nameBlessed (gave took : Bool) := gave || took

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum» then decide ((words.drop 0).take 3 = ["רבי", "תנחום", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-tanchum» = true ∧
     (words.drop 7).take 4 = ["כוס", "ישועות", "אשא", "ובשם"]) ∧
    (callsTheName s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-tanchum» = true ∧
     (words.drop 28).take 3 = ["לקח", "יהי", "שם"]) ∧
    (nameBlessed false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BlessingForGoodAndForBad
