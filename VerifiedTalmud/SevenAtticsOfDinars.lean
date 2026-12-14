import VerifiedTalmud.Catalog
/-! 133b:8–9. The numbers count attics of dinars. They had seven and lacked six of the thirteen. Yosef ben Yo’ezer (the catalog’s Yose ben Yo’ezer, whose aliases include this spelling) consecrated one attic and his son six, seven in all. -/
namespace Talmud.SevenAtticsOfDinars
open Catalog

def paragraph8 : List String := ["אמטייה", "שמוה", "בתליסרי", "עליאתא", "דדינרי", "אמרי", "ליה", "שבע", "איכא", "שית", "ליכא", "אמר", "להו", "שבע", "הבו", "לי", "שית", "הרי", "הן", "מוקדשות", "לשמים"]
def paragraph9 : List String := ["עמדו", "וכתבו", "יוסף", "בן", "יועזר", "הכניס", "אחת", "ובנו", "הכניס", "שש", "ואיכא", "דאמרי", "יוסף", "בן", "יועזר", "הכניס", "אחת", "ובנו", "הוציא", "שבע"]

def words : List String := paragraph8 ++ paragraph9
abbrev appraised : Nat := 13
abbrev consecrated (father son : Nat) : Nat := father + son

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 21).take 5 = ["עמדו", "וכתבו", "יוסף", "בן", "יועזר"]) else
  false

theorem textualCase  :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 5).take 6 = ["אמרי", "ליה", "שבע", "איכא", "שית", "ליכא"]) ∧
    (appraised - 7 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 23).take 8 = ["יוסף", "בן", "יועזר", "הכניס", "אחת", "ובנו", "הכניס", "שש"]) ∧
    (consecrated 1 6 = 7 ∧ consecrated 1 6 + 6 = appraised) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenAtticsOfDinars
